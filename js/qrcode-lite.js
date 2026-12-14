/* Minimal standalone QR Code generator (Byte mode, Level M, Versions 1..12) */
(function (global) {
  const EXP = new Uint8Array(512);
  const LOG = new Uint8Array(256);
  for (let i = 0, x = 1; i < 255; i++) {
    EXP[i] = x;
    LOG[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) EXP[i] = EXP[i - 255];

  function gfMul(a, b) {
    return a === 0 || b === 0 ? 0 : EXP[LOG[a] + LOG[b]];
  }

  function rsGenPoly(deg) {
    let poly = [1];
    for (let i = 0; i < deg; i++) {
      const next = new Array(poly.length + 1).fill(0);
      const factor = EXP[i];
      for (let j = 0; j < poly.length; j++) {
        next[j] ^= poly[j];
        next[j + 1] ^= gfMul(poly[j], factor);
      }
      poly = next;
    }
    return poly;
  }

  function rsEncode(data, ecLen) {
    const gen = rsGenPoly(ecLen);
    const out = new Uint8Array(data.length + ecLen);
    out.set(data);
    for (let i = 0; i < data.length; i++) {
      const coef = out[i];
      if (coef !== 0) {
        for (let j = 1; j < gen.length; j++) {
          out[i + j] ^= gfMul(gen[j], coef);
        }
      }
    }
    return out.slice(data.length);
  }

  // Level M table: [version, totalDataBytes, ecBytesPerBlock, [[numBlocks, dataBytesPerBlock], ...], alignmentCenters]
  const VERSIONS_M = [
    null,
    [1, 16, 10, [[1, 16]], []],
    [2, 28, 16, [[1, 28]], [6, 18]],
    [3, 44, 26, [[1, 44]], [6, 22]],
    [4, 64, 18, [[2, 32]], [6, 26]],
    [5, 86, 24, [[2, 43]], [6, 30]],
    [6, 108, 16, [[4, 27]], [6, 34]],
    [7, 124, 18, [[4, 31]], [6, 22, 38]],
    [8, 154, 22, [[2, 38], [2, 39]], [6, 24, 42]],
    [9, 182, 22, [[3, 36], [2, 37]], [6, 26, 46]],
    [10, 216, 26, [[4, 43], [1, 44]], [6, 28, 50]],
    [11, 254, 30, [[1, 50], [4, 51]], [6, 30, 54]],
    [12, 290, 22, [[6, 36], [2, 37]], [6, 32, 58]]
  ];

  // Format info for Level M (00), masks 0..7 (precomputed BCH + XOR 0x5412)
  const FORMAT_M = [0x5412, 0x5125, 0x5e7c, 0x5b4b, 0x45f9, 0x40ce, 0x4f97, 0x4aa0];
  // Version info for versions 7..12
  const VERSION_INFO = {
    7: 0x07c94, 8: 0x085bc, 9: 0x09a99, 10: 0x0a4d3, 11: 0x0bbf6, 12: 0x0c762
  };

  function encodeQR(text) {
    const bytes = new TextEncoder().encode(text);
    let spec = null;
    for (let v = 1; v < VERSIONS_M.length; v++) {
      const cap = VERSIONS_M[v][1];
      const headerBits = 4 + (v <= 9 ? 8 : 16);
      if (Math.ceil((headerBits + bytes.length * 8) / 8) <= cap) {
        spec = VERSIONS_M[v];
        break;
      }
    }
    if (!spec) throw new Error("URL too long for QR");

    const [ver, totalData, ecPerBlock, groups, align] = spec;
    const bits = [];
    const pushBits = (val, len) => {
      for (let i = len - 1; i >= 0; i--) bits.push((val >> i) & 1);
    };

    pushBits(0b0100, 4); // Byte mode
    pushBits(bytes.length, ver <= 9 ? 8 : 16);
    for (let i = 0; i < bytes.length; i++) pushBits(bytes[i], 8);

    const maxBits = totalData * 8;
    for (let i = 0; i < 4 && bits.length < maxBits; i++) bits.push(0);
    while (bits.length % 8 !== 0) bits.push(0);

    const dataBytes = [];
    for (let i = 0; i < bits.length; i += 8) {
      let b = 0;
      for (let j = 0; j < 8; j++) b = (b << 1) | bits[i + j];
      dataBytes.push(b);
    }
    const pads = [0xec, 0x11];
    for (let p = 0; dataBytes.length < totalData; p++) dataBytes.push(pads[p & 1]);

    // Split into blocks and compute RS ECC
    const blocks = [];
    const ecs = [];
    let offset = 0;
    for (const [count, len] of groups) {
      for (let i = 0; i < count; i++) {
        const blk = dataBytes.slice(offset, offset + len);
        offset += len;
        blocks.push(blk);
        ecs.push(rsEncode(blk, ecPerBlock));
      }
    }

    // Interleave
    const codewords = [];
    const maxBlk = Math.max(...blocks.map((b) => b.length));
    for (let i = 0; i < maxBlk; i++) {
      for (const blk of blocks) if (i < blk.length) codewords.push(blk[i]);
    }
    for (let i = 0; i < ecPerBlock; i++) {
      for (const ec of ecs) codewords.push(ec[i]);
    }

    const size = ver * 4 + 17;
    const mod = Array.from({ length: size }, () => new Uint8Array(size));
    const isFn = Array.from({ length: size }, () => new Uint8Array(size));

    const setFn = (r, c, dark) => {
      if (r >= 0 && r < size && c >= 0 && c < size) {
        mod[r][c] = dark ? 1 : 0;
        isFn[r][c] = 1;
      }
    };

    const drawFinder = (r, c) => {
      for (let dr = -1; dr <= 7; dr++) {
        for (let dc = -1; dc <= 7; dc++) {
          const rr = r + dr, cc = c + dc;
          if (rr < 0 || rr >= size || cc < 0 || cc >= size) continue;
          const inOuter = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
          const border = dr === 0 || dr === 6 || dc === 0 || dc === 6;
          const inner = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
          setFn(rr, cc, inOuter && (border || inner));
        }
      }
    };

    drawFinder(0, 0);
    drawFinder(0, size - 7);
    drawFinder(size - 7, 0);

    // Alignment patterns
    for (const r of align) {
      for (const c of align) {
        if (isFn[r][c]) continue;
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            const dist = Math.max(Math.abs(dr), Math.abs(dc));
            setFn(r + dr, c + dc, dist !== 1);
          }
        }
      }
    }

    // Timing patterns
    for (let i = 8; i < size - 8; i++) {
      if (!isFn[6][i]) setFn(6, i, i % 2 === 0);
      if (!isFn[i][6]) setFn(i, 6, i % 2 === 0);
    }

    // Dark module & reserve format areas
    setFn(size - 8, 8, true);
    for (let i = 0; i < 9; i++) {
      if (!isFn[8][i]) setFn(8, i, false);
      if (!isFn[i][8]) setFn(i, 8, false);
    }
    for (let i = 0; i < 8; i++) {
      if (!isFn[8][size - 1 - i]) setFn(8, size - 1 - i, false);
      if (!isFn[size - 1 - i][8]) setFn(size - 1 - i, 8, false);
    }

    // Version info
    if (ver >= 7 && VERSION_INFO[ver]) {
      const vBits = VERSION_INFO[ver];
      for (let i = 0; i < 18; i++) {
        const dark = ((vBits >> i) & 1) === 1;
        const r = Math.floor(i / 3), c = size - 11 + (i % 3);
        setFn(r, c, dark);
        setFn(c, r, dark);
      }
    }

    // Place data bits
    let bitIdx = 0;
    const totalBits = codewords.length * 8;
    for (let right = size - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      const upward = ((right + 1) & 2) === 0;
      for (let step = 0; step < size; step++) {
        const r = upward ? size - 1 - step : step;
        for (let dx = 0; dx < 2; dx++) {
          const c = right - dx;
          if (isFn[r][c]) continue;
          let dark = 0;
          if (bitIdx < totalBits) {
            dark = (codewords[bitIdx >> 3] >> (7 - (bitIdx & 7))) & 1;
            bitIdx++;
          }
          mod[r][c] = dark;
        }
      }
    }

    // Mask 0 ((r + c) % 2 === 0) is simple and clean; apply mask 0 and write format bits
    const maskId = 0;
    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (!isFn[r][c] && ((r + c) % 2 === 0)) mod[r][c] ^= 1;
      }
    }

    const fmt = FORMAT_M[maskId];
    for (let i = 0; i < 15; i++) {
      const bit = (fmt >> i) & 1;
      if (i < 6) mod[i][8] = bit;
      else if (i < 8) mod[i + 1][8] = bit;
      else mod[size - 15 + i][8] = bit;

      if (i < 8) mod[8][size - 1 - i] = bit;
      else if (i < 9) mod[8][15 - i] = bit;
      else mod[8][14 - i] = bit;
    }

    return { size, mod };
  }

  global.renderQRCode = function (canvas, text, pxSize) {
    if (!canvas || !text) return;
    const { size, mod } = encodeQR(text);
    const quiet = 3;
    const total = size + quiet * 2;
    const scale = Math.max(2, Math.floor((pxSize || 152) / total));
    const dim = total * scale;
    canvas.width = dim;
    canvas.height = dim;
    const ctx = canvas.getContext("2d");
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(0, 0, dim, dim);
    ctx.fillStyle = "#0b1424";
    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (mod[r][c]) {
          ctx.fillRect((c + quiet) * scale, (r + quiet) * scale, scale, scale);
        }
      }
    }
  };
})(window);

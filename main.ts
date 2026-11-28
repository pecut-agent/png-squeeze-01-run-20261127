// Lossless PNG squeezer for 1280x720 RGBA screenshots.
// Approach: colour-type reduction (palette of at most 256 colours keyed on
// the full RGBA value, grey / grey+alpha, RGB, RGBA, plus a tRNS key when
// one fully transparent value covers every non-opaque pixel), a fixed
// deterministic search over per-row filter choices (every fixed filter,
// minimum-sum, entropy, distinct-pairs and a brute-force row choice scored
// by zlib against the preceding bytes), and an optimal-parsing deflate
// (longest-match search plus a shortest-path parse under iterated Huffman
// costs, in the manner of zopfli) with zlib level 9 as a fallback. The
// smallest exact file wins. All work is budgeted by fixed iteration counts,
// never by the clock, so two runs write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- PNG primitives ----------
const SIG = [137, 80, 78, 71, 13, 10, 26, 10];
const CRC = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(b, s, e) {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC[(c ^ b[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function pngOf(width, height, ct, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  ihdr[8] = 8;
  ihdr[9] = ct;
  const parts = [Uint8Array.from(SIG), chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let n = 0;
  for (const p of parts) n += p.length;
  const out = new Uint8Array(n);
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode any contest-accepted PNG to RGBA (inputs are stored type 6, but
// every accepted colour type is handled).
function decode(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, w = 0, h = 0, ct = 6, plte = null, trns = null;
  const idat = [];
  while (at + 12 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      w = dv.getUint32(0); h = dv.getUint32(4); ct = data[9];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const bpp = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct];
  const stride = w * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    }
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = plte[e * 3]; rgba[d + 1] = plte[e * 3 + 1]; rgba[d + 2] = plte[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { w, h, rgba };
}

// ---------- Colour forms ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = rgba[d] * 16777216 + rgba[d + 1] * 65536 + rgba[d + 2] * 256 + rgba[d + 3];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => ({
    r: Math.floor(c / 16777216), g: Math.floor(c / 65536) % 256, b: Math.floor(c / 256) % 256, a: c % 256,
    key: c, count: counts.get(c),
  }));
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(rgba[d] * 16777216 + rgba[d + 1] * 65536 + rgba[d + 2] * 256 + rgba[d + 3]);
  }
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ ct: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  const n = rgba.length >>> 2;
  const samples = new Uint8Array(n * bpp);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += bpp) {
    if (ct === 0) samples[s] = rgba[d];
    else if (ct === 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 3]; }
    else if (ct === 2) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; }
    else { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; samples[s + 3] = rgba[d + 3]; }
  }
  forms.push({ ct, bpp, samples, plte: null, trns });
  return forms;
}

// ---------- Filtering ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
const HIST = new Uint32Array(256);
function entropyCost(row) {
  HIST.fill(0);
  for (let i = 0; i < row.length; i++) HIST[row[i]]++;
  let cost = 0;
  for (let i = 0; i < 256; i++) { const c = HIST[i]; if (c > 0) cost += c * Math.log2(c); }
  return -cost;
}
const SEEN = new Uint32Array(65536);
let stamp = 0;
function pairsCost(row) {
  stamp++;
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (SEEN[pair] !== stamp) { SEEN[pair] = stamp; n++; }
  }
  return n;
}
function filtered(samples, w, h, bpp, choice) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = choice === 'brute' ? raw.subarray(Math.max(0, at - 32768), at) : null;
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'entropy') cost = entropyCost(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsCost(trial[t].subarray(1));
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- Optimal-parsing deflate ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LENSYM = new Uint8Array(259);
const DISTSYM = new Uint16Array(32769);
for (let l = 3; l <= 258; l++) { let s = 28; while (LEN_BASE[s] > l) s--; LENSYM[l] = s; }
for (let d = 1; d <= 32768; d++) { let s = 29; while (DIST_BASE[s] > d) s--; DISTSYM[d] = s; }
const CLEN_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// Match lengths worth trying in the parse for each longest-match length:
// every length up to 10, then the end of each length symbol's range (lengths
// inside a range cost the same and land earlier), plus the length itself.
const CAND_LENGTHS = (() => {
  const ends = [];
  for (let s = 0; s < 29; s++) ends.push(LEN_BASE[s] + (1 << LEN_EXTRA[s]) - 1);
  const table = [];
  for (let ml = 0; ml <= 258; ml++) {
    const list = [];
    for (let l = 3; l <= Math.min(ml, 10); l++) list.push(l);
    for (const e of ends) if (e > 10 && e < ml) list.push(e);
    if (ml > 10) list.push(ml);
    table.push(list);
  }
  return table;
})();

// Length-limited Huffman code lengths by the package-merge algorithm.
function packageMerge(counts, maxBits) {
  const n = counts.length;
  const lengths = new Uint8Array(n);
  const items = [];
  for (let i = 0; i < n; i++) if (counts[i] > 0) items.push({ w: counts[i], syms: [i] });
  if (items.length === 0) return lengths;
  if (items.length === 1) { lengths[items[0].syms[0]] = 1; return lengths; }
  items.sort((a, b) => a.w - b.w || a.syms[0] - b.syms[0]);
  let list = items;
  for (let level = 0; level < maxBits - 1; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < list.length; i += 2) packaged.push({ w: list[i].w + list[i + 1].w, syms: list[i].syms.concat(list[i + 1].syms) });
    const merged = [];
    let a = 0, b = 0;
    while (a < items.length || b < packaged.length) {
      if (b >= packaged.length || (a < items.length && items[a].w <= packaged[b].w)) merged.push(items[a++]);
      else merged.push(packaged[b++]);
    }
    list = merged;
  }
  const need = 2 * items.length - 2;
  for (let i = 0; i < need && i < list.length; i++) for (const s of list[i].syms) lengths[s]++;
  return lengths;
}
function canonicalCodes(lengths) {
  const blCount = new Int32Array(16);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let b = 1; b <= 15; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) if (lengths[i]) codes[i] = nextCode[lengths[i]]++;
  return codes;
}
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((code >>> i) & 1);
  return r;
}

// Symbols are parallel arrays: symVal (literal byte, or match length),
// symDist (0 for a literal). A block is [start, end) into them.
function rleLengths(litLengths, distLengths) {
  let hlit = 288;
  while (hlit > 257 && litLengths[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLengths[hdist - 1] === 0) hdist--;
  const seq = [];
  const all = new Uint8Array(hlit + hdist);
  all.set(litLengths.subarray(0, hlit), 0);
  all.set(distLengths.subarray(0, hdist), hlit);
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(138, r); seq.push(18, take - 11, 7); r -= take; }
      if (r >= 3) { seq.push(17, r - 3, 3); r = 0; }
      while (r-- > 0) seq.push(0, 0, 0);
    } else {
      seq.push(v, 0, 0);
      let r = run - 1;
      while (r >= 3) { const take = Math.min(6, r); seq.push(16, take - 3, 2); r -= take; }
      while (r-- > 0) seq.push(v, 0, 0);
    }
    i += run;
  }
  return { hlit, hdist, seq };
}
function blockBits(symVal, symDist, start, end, litLengths, distLengths, dynamic) {
  let bits = 3;
  if (dynamic) {
    const { seq } = rleLengths(litLengths, distLengths);
    const cc = new Int32Array(19);
    for (let i = 0; i < seq.length; i += 3) cc[seq[i]]++;
    const cl = packageMerge(cc, 7);
    let hclen = 19;
    while (hclen > 4 && cl[CLEN_ORDER[hclen - 1]] === 0) hclen--;
    bits += 5 + 5 + 4 + hclen * 3;
    for (let i = 0; i < seq.length; i += 3) bits += cl[seq[i]] + seq[i + 2];
  }
  for (let i = start; i < end; i++) {
    if (symDist[i] === 0) bits += litLengths[symVal[i]];
    else {
      const ls = LENSYM[symVal[i]];
      bits += litLengths[257 + ls] + LEN_EXTRA[ls];
      const ds = DISTSYM[symDist[i]];
      bits += distLengths[ds] + DIST_EXTRA[ds];
    }
  }
  bits += litLengths[256];
  return bits;
}

function deflateOptimal(data) {
  const n = data.length;
  if (n === 0) return Uint8Array.from([0x78, 0x01, 1, 0, 0, 0xff, 0xff, 0, 0, 0, 1]);
  // Longest matches by hash chains; matches extended four bytes at a time.
  const padded = new Uint8Array(n + 8);
  padded.set(data);
  const words = new Uint32Array(padded.buffer);
  const wordAt = (p) => {
    const idx = p >> 2;
    const off = (p & 3) * 8;
    return off === 0 ? words[idx] : (words[idx] >>> off) | (words[idx + 1] << (32 - off));
  };
  const matchLen = new Uint16Array(n);
  const matchDist = new Uint16Array(n);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  for (let i = 0; i < n; i++) {
    if (i + 2 < n) {
      const h = ((data[i] << 8) ^ (data[i + 1] << 4) ^ data[i + 2]) & 0xffff;
      const maxLen = Math.min(258, n - i);
      let bestLen = 0, bestDist = 0;
      let cand = head[h];
      let chain = 0;
      let chainLimit = 96;
      while (cand >= 0 && chain < chainLimit && i - cand <= 32768) {
        if (data[cand + bestLen] === data[i + bestLen]) {
          let l = 0;
          while (l + 4 <= maxLen) {
            const x = wordAt(cand + l) ^ wordAt(i + l);
            if (x === 0) { l += 4; continue; }
            l += (x & 0xff) !== 0 ? 0 : (x & 0xff00) !== 0 ? 1 : (x & 0xff0000) !== 0 ? 2 : 3;
            break;
          }
          while (l < maxLen && data[cand + l] === data[i + l]) l++;
          if (l > bestLen) {
            bestLen = l;
            bestDist = i - cand;
            if (l >= maxLen) break;
            if (l >= 32) chainLimit = Math.min(chainLimit, chain + 16);
          }
        }
        cand = prev[cand];
        chain++;
      }
      if (bestLen >= 3) { matchLen[i] = bestLen; matchDist[i] = bestDist; }
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Huffman costs seeded by a greedy parse, then iterated shortest-path passes.
  const litCost = new Float64Array(288);
  const distCost = new Float64Array(30);
  const lenCost = new Float64Array(259);
  const setCosts = (litCounts, distCounts) => {
    const ll = packageMerge(litCounts, 15);
    const dl = packageMerge(distCounts, 15);
    for (let i = 0; i < 288; i++) litCost[i] = ll[i] === 0 ? 15 : ll[i];
    for (let i = 0; i < 30; i++) distCost[i] = dl[i] === 0 ? 15 : dl[i];
    for (let l = 3; l <= 258; l++) { const s = LENSYM[l]; lenCost[l] = litCost[257 + s] + LEN_EXTRA[s]; }
  };
  {
    const litCounts = new Int32Array(288);
    const distCounts = new Int32Array(30);
    litCounts[256] = 1;
    for (let i = 0; i < n;) {
      const ml = matchLen[i];
      if (ml >= 3) { litCounts[257 + LENSYM[ml]]++; distCounts[DISTSYM[matchDist[i]]]++; i += ml; }
      else { litCounts[data[i]]++; i++; }
    }
    setCosts(litCounts, distCounts);
  }
  const cost = new Float64Array(n + 1);
  const from = new Int32Array(n + 1);
  const fromLen = new Uint16Array(n + 1);
  const fromDist = new Uint16Array(n + 1);
  const symVal = new Int32Array(n);
  const symDist = new Int32Array(n);
  const revVal = new Int32Array(n);
  const revDist = new Int32Array(n);
  let symCount = 0;
  for (let iter = 0; iter < 3; iter++) {
    cost.fill(Infinity);
    cost[0] = 0;
    for (let i = 0; i < n; i++) {
      const ci = cost[i];
      if (ci === Infinity) continue;
      const lc = ci + litCost[data[i]];
      if (lc < cost[i + 1]) { cost[i + 1] = lc; from[i + 1] = i; fromLen[i + 1] = 0; }
      const ml = matchLen[i];
      if (ml >= 3) {
        const d = matchDist[i];
        const ds = DISTSYM[d];
        const dc = distCost[ds] + DIST_EXTRA[ds];
        const cands = CAND_LENGTHS[ml];
        for (let k = 0; k < cands.length; k++) {
          const l = cands[k];
          const c = ci + lenCost[l] + dc;
          if (c < cost[i + l]) { cost[i + l] = c; from[i + l] = i; fromLen[i + l] = l; fromDist[i + l] = d; }
        }
      }
    }
    let pos = n;
    let rc = 0;
    while (pos > 0) {
      const f = from[pos];
      if (fromLen[pos] === 0) { revVal[rc] = data[f]; revDist[rc] = 0; }
      else { revVal[rc] = fromLen[pos]; revDist[rc] = fromDist[pos]; }
      rc++;
      pos = f;
    }
    for (let i = 0; i < rc; i++) { symVal[i] = revVal[rc - 1 - i]; symDist[i] = revDist[rc - 1 - i]; }
    symCount = rc;
    if (iter < 2) {
      const litCounts = new Int32Array(288);
      const distCounts = new Int32Array(30);
      litCounts[256] = 1;
      for (let i = 0; i < symCount; i++) {
        if (symDist[i] === 0) litCounts[symVal[i]]++;
        else { litCounts[257 + LENSYM[symVal[i]]]++; distCounts[DISTSYM[symDist[i]]]++; }
      }
      setCosts(litCounts, distCounts);
    }
  }
  // Emit in blocks of at most 50000 symbols, each with its own Huffman
  // tables (dynamic or fixed, whichever is fewer bits).
  const fixedLit = new Uint8Array(288);
  for (let i = 0; i < 288; i++) fixedLit[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  const fixedDist = new Uint8Array(30).fill(5);
  const out = new Uint8Array(n + 1024);
  let outLen = 0;
  let bitBuf = 0, bitCount = 0;
  const writeBits = (code, len) => {
    bitBuf |= code << bitCount;
    bitCount += len;
    while (bitCount >= 8) { out[outLen++] = bitBuf & 0xff; bitBuf >>>= 8; bitCount -= 8; }
  };
  const writeHuff = (code, len) => writeBits(reverseBits(code, len), len);
  // Pick the block size (symbols per block) with the fewest total bits.
  const blockPlan = (blockSyms) => {
    let total = 0;
    for (let start = 0; start < symCount; start += blockSyms) {
      const end = Math.min(symCount, start + blockSyms);
      const litCounts = new Int32Array(288);
      const distCounts = new Int32Array(30);
      litCounts[256] = 1;
      for (let i = start; i < end; i++) {
        if (symDist[i] === 0) litCounts[symVal[i]]++;
        else { litCounts[257 + LENSYM[symVal[i]]]++; distCounts[DISTSYM[symDist[i]]]++; }
      }
      const dynLit = packageMerge(litCounts, 15);
      const dynDist = packageMerge(distCounts, 15);
      total += Math.min(
        blockBits(symVal, symDist, start, end, dynLit, dynDist, true),
        blockBits(symVal, symDist, start, end, fixedLit, fixedDist, false),
      );
    }
    return total;
  };
  let BLOCK_SYMS = symCount;
  let bestBits = blockPlan(symCount);
  for (const size of [25000, 50000, 100000]) {
    if (size >= symCount) continue;
    const bits = blockPlan(size);
    if (bits < bestBits) { bestBits = bits; BLOCK_SYMS = size; }
  }
  for (let start = 0; start < symCount; start += BLOCK_SYMS) {
    const end = Math.min(symCount, start + BLOCK_SYMS);
    const isFinal = end === symCount;
    const litCounts = new Int32Array(288);
    const distCounts = new Int32Array(30);
    litCounts[256] = 1;
    for (let i = start; i < end; i++) {
      if (symDist[i] === 0) litCounts[symVal[i]]++;
      else { litCounts[257 + LENSYM[symVal[i]]]++; distCounts[DISTSYM[symDist[i]]]++; }
    }
    const dynLit = packageMerge(litCounts, 15);
    const dynDist = packageMerge(distCounts, 15);
    const dynBits = blockBits(symVal, symDist, start, end, dynLit, dynDist, true);
    const fixBits = blockBits(symVal, symDist, start, end, fixedLit, fixedDist, false);
    writeBits(isFinal ? 1 : 0, 1);
    let litLengths, distLengths;
    if (dynBits <= fixBits) {
      writeBits(2, 2);
      litLengths = dynLit;
      distLengths = dynDist;
      const { hlit, hdist, seq } = rleLengths(litLengths, distLengths);
      writeBits(hlit - 257, 5);
      writeBits(hdist - 1, 5);
      const cc = new Int32Array(19);
      for (let i = 0; i < seq.length; i += 3) cc[seq[i]]++;
      const cl = packageMerge(cc, 7);
      let hclen = 19;
      while (hclen > 4 && cl[CLEN_ORDER[hclen - 1]] === 0) hclen--;
      writeBits(hclen - 4, 4);
      for (let k = 0; k < hclen; k++) writeBits(cl[CLEN_ORDER[k]], 3);
      const clCodes = canonicalCodes(cl);
      for (let i = 0; i < seq.length; i += 3) {
        writeHuff(clCodes[seq[i]], cl[seq[i]]);
        if (seq[i + 2]) writeBits(seq[i + 1], seq[i + 2]);
      }
    } else {
      writeBits(1, 2);
      litLengths = fixedLit;
      distLengths = fixedDist;
    }
    const litCodes = canonicalCodes(litLengths);
    const distCodes = canonicalCodes(distLengths);
    for (let i = start; i < end; i++) {
      if (symDist[i] === 0) writeHuff(litCodes[symVal[i]], litLengths[symVal[i]]);
      else {
        const ls = LENSYM[symVal[i]];
        writeHuff(litCodes[257 + ls], litLengths[257 + ls]);
        if (LEN_EXTRA[ls]) writeBits(symVal[i] - LEN_BASE[ls], LEN_EXTRA[ls]);
        const ds = DISTSYM[symDist[i]];
        writeHuff(distCodes[ds], distLengths[ds]);
        if (DIST_EXTRA[ds]) writeBits(symDist[i] - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    writeHuff(litCodes[256], litLengths[256]);
  }
  if (bitCount > 0) out[outLen++] = bitBuf & 0xff;
  let a = 1, b = 0;
  for (let i = 0; i < n; i += 5552) {
    const e = Math.min(n, i + 5552);
    for (let j = i; j < e; j++) { a += data[j]; b += a; }
    a %= 65521;
    b %= 65521;
  }
  const result = new Uint8Array(2 + outLen + 4);
  result[0] = 0x78;
  result[1] = 0xda;
  result.set(out.subarray(0, outLen), 2);
  new DataView(result.buffer).setUint32(2 + outLen, ((b << 16) | a) >>> 0);
  return result;
}

// ---------- Squeeze ----------
const SCREEN_OPTS = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const CHEAP_CHOICES = [0, 1, 2, 4, 'minsum', 'entropy', 'pairs'];

function squeeze(rgba, w, h) {
  const candidates = [];
  const formBest = [];
  for (const form of formsOf(rgba)) {
    const overhead = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    let best = Infinity;
    for (const choice of CHEAP_CHOICES) {
      const data = filtered(form.samples, w, h, form.bpp, choice);
      const bytes = deflateSync(data, SCREEN_OPTS).length + overhead;
      candidates.push({ form, data, bytes });
      if (bytes < best) best = bytes;
    }
    formBest.push({ form, overhead, best });
  }
  formBest.sort((x, y) => x.best - y.best);
  const bruteForms = formBest.filter((f) => f.best <= formBest[0].best * 1.02 + 64).slice(0, 2);
  for (const { form, overhead } of bruteForms) {
    const data = filtered(form.samples, w, h, form.bpp, 'brute');
    const bytes = deflateSync(data, SCREEN_OPTS).length + overhead;
    candidates.push({ form, data, bytes });
  }
  candidates.sort((x, y) => x.bytes - y.bytes);
  let best = null;
  const consider = (cand, idat) => {
    const png = pngOf(w, h, cand.form.ct, cand.form.plte, cand.form.trns, idat);
    if (best === null || png.length < best.length) best = png;
  };
  consider(candidates[0], deflateOptimal(candidates[0].data));
  for (const cand of candidates.slice(0, 2)) {
    consider(cand, deflateSync(cand.data, { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY }));
  }
  consider(candidates[0], deflateSync(candidates[0].data, { level: 9, memLevel: 9, strategy: constants.Z_FILTERED }));
  if (candidates.length > 1 && candidates[1].bytes <= candidates[0].bytes * 1.005 + 32) {
    consider(candidates[1], deflateOptimal(candidates[1].data));
  }
  return best;
}

for (const id of readdirSync(I).sort()) {
  const image = decode(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.w, image.h));
}

// png-squeeze-01 entry: lossless PNG recompressor.
// Strategy: reduce colour type (palette <=256 colours, grey, grey+alpha,
// RGB/RGBA, single transparent colour via tRNS), filter every row with the
// best of the five PNG filters under several per-row heuristics, screen the
// candidate streams with real zlib deflate, and keep the smallest file.
// Deterministic: all choices are by work and byte counts, never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants } from 'node:zlib';

// ---------- PNG chunk writing ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------- PNG decoding (input is a stored RGBA PNG, but decode generally) ----------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodeInput(bytes) {
  // Collect IDAT payload and IHDR; input per the contest is colour type 6.
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, colourType = 6;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8); height = view.getUint32(at + 12);
      colourType = data[9];
    } else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
    if (type === 'IEND') break;
  }
  if (colourType !== 6) throw new Error('unexpected input colour type ' + colourType);
  const stride = width * 4;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: height * (stride + 1) + 1 });
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) rgba.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) {
      const a = i >= 4 ? rgba[o + i - 4] : 0, b = y > 0 ? rgba[p + i] : 0, c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
      rgba[o + i] = raw[src + i] + paeth(a, b, c);
    }
  }
  return { rgba, width, height };
}

// ---------- Image analysis and reduced forms ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true, many = false;
  const counts = new Map();
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([c, count]) => ({
    rgba: [(c >>> 24) & 255, (c >>> 16) & 255, (c >>> 8) & 255, c & 255], count, key: c,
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
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    out[s] = rgba[d];
    if (ct === 4) out[s + 1] = rgba[d + 3];
    else if (ct === 2) { out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    if (order === 'value') return x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  }
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance', 'value']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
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
    if (key !== null) trns = Uint8Array.of(0, (key >>> 16) & 255, 0, (key >>> 8) & 255, 0, key & 255);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------- Filtering ----------
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev === null ? 0 : prev[i], c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
// Precomputed f*log2(f) for entropy estimates of a filtered row.
const FLOGF = new Float64Array(8192);
for (let f = 2; f < FLOGF.length; f++) FLOGF[f] = f * Math.log2(f);
function rowCosts(row) {
  // Returns [signedSum, entropyBitsApprox, zeroRunScore] for a filtered row.
  let signed = 0, zeros = 0;
  const freq = new Uint16Array(256);
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    signed += v < 128 ? v : 256 - v;
    freq[v]++;
    if (v === 0) zeros++;
  }
  let ent = 0;
  for (let v = 0; v < 256; v++) if (freq[v] > 1) ent += FLOGF[freq[v]];
  // entropy of the row in bits is roughly len*log2(len) - ent; lower ent-term
  // spread means higher entropy, so cost = -ent adjusted: use len*8 - ent*?
  // We compare rows of equal length, so maximising ent minimises entropy.
  return [signed, -ent, -zeros];
}
// Build filtered raw data choosing each row's filter by heuristic `mode`:
// 0 = minimum signed sum, 1 = minimum entropy estimate, 2 = signed sum with
// a bonus for keeping the previous row's filter (deflate-friendly runs),
// 3 = one fixed filter (mode-10 gives the filter type).
function filtered(samples, width, height, bpp, mode) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const pairSeen = new Uint32Array(65536);
  let pairStamp = 0;
  let prevType = -1;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type;
    if (mode >= 10) {
      type = mode - 10;
      filterRowInto(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
    } else {
      let best = Infinity;
      type = 0;
      for (let t = 0; t < 5; t++) {
        filterRowInto(t, cur, prev, bpp, trials[t]);
        const c = rowCosts(trials[t]);
        let cost;
        if (mode === 0) cost = c[0];
        else if (mode === 1) cost = c[1] * 1024 + c[0] * 0.001;
        else if (mode === 3) {
          // Fewest distinct neighbouring byte pairs in the filtered row.
          pairStamp++;
          let pairs = 0;
          const row = trials[t];
          for (let i = 1; i < row.length; i++) {
            const pr = (row[i - 1] << 8) | row[i];
            if (pairSeen[pr] !== pairStamp) { pairSeen[pr] = pairStamp; pairs++; }
          }
          cost = pairs * 4096 + c[0] * 0.001;
        }
        else cost = c[0] + (t === prevType ? 0 : stride * 0.06) + c[1] * 64;
        if (cost < best) { best = cost; type = t; }
      }
      raw.set(trials[type], at + 1);
    }
    raw[at] = type;
    prevType = type;
  }
  return raw;
}

// ---------- Compression of one image ----------
function compressImage(rgba, width, height) {
  let best = null; // {form, zlib, total}
  const consider = (form, zlib) => {
    const extra = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    const total = zlib.length + extra;
    if (best === null || total < best.total) best = { form, zlib: new Uint8Array(zlib), total };
  };
  for (const form of formsOf(rgba)) {
    // Screen candidate filterings at level 6, keep the two best streams'
    // raw data for a level-9 rematch.
    const screened = [];
    const modes = form.colourType === 3 ? [10, 0, 1, 2, 3] : [10, 11, 0, 1, 2, 3, 14, 12];
    for (const mode of modes) {
      const raw = filtered(form.samples, width, height, form.bpp, mode);
      const z = deflateSync(raw, { level: 6, memLevel: 8 });
      screened.push({ raw, len: z.length });
      consider(form, z);
    }
    screened.sort((a, b) => a.len - b.len);
    for (const cand of screened.slice(0, 2)) {
      consider(form, deflateSync(cand.raw, { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY }));
      consider(form, deflateSync(cand.raw, { level: 9, memLevel: 9, strategy: constants.Z_FILTERED }));
    }
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- Main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodeInput(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), compressImage(rgba, width, height));
}

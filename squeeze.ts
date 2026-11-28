// squeeze.ts — an optimal-parsing deflate compressor in the manner of zopfli,
// written from scratch on Node's built-in types only. Given the filtered byte
// stream of one PNG image it produces a complete zlib stream (header, deflate
// blocks, Adler-32) that is usually several percent smaller than zlib level 9.
//
// Method:
//   1. A hash-chain match finder records, for every position, the longest
//      match (and a cheap-distance secondary match) the window holds.
//   2. A greedy parse seeds symbol statistics; a shortest-path parse over the
//      data under the resulting Huffman cost model follows, and the two
//      alternate: each parse's own frequencies price the next one.
//   3. Block boundaries are chosen greedily: the single split whose exact
//      encoded cost — headers included — falls the most is applied again
//      and again (up to seven blocks). Each block's data range is then
//      re-parsed under that block's own symbol statistics, zopfli's
//      squeeze refinement; a block keeps a re-parse only when its exact
//      encoded size falls. The result is encoded with length-limited
//      Huffman codes (package-merge, at most 15 bits).
//
// Everything is a deterministic function of the input bytes: iteration counts
// and search caps derive from the input length alone, never from a clock.

// ---------- deflate constants ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_CODE = new Int16Array(259); // length -> symbol index into LEN_BASE (0-based; symbol = 257 + idx)
const LEN_SYM_EXTRA = new Int16Array(259);
for (let len = 3; len <= 258; len++) {
  if (len === 258) { LEN_CODE[len] = 28; LEN_SYM_EXTRA[len] = 0; continue; }
  let idx = 0;
  while (idx < 28 && LEN_BASE[idx + 1] <= len) idx++;
  LEN_CODE[len] = idx;
  LEN_SYM_EXTRA[len] = LEN_EXTRA[idx];
}
const DIST_CODE = new Int16Array(32769); // distance -> symbol 0..29
const DIST_SYM_EXTRA = new Int16Array(32769);
for (let d = 1; d <= 32768; d++) {
  let idx = 0;
  while (idx < 29 && DIST_BASE[idx + 1] <= d) idx++;
  DIST_CODE[d] = idx;
  DIST_SYM_EXTRA[d] = DIST_EXTRA[idx];
}
// Lengths worth trying in the shortest-path parse: every length up to 10,
// then the first length of each length-code range, so a candidate sits at
// every point where a match's price changes.
const LEN_CANDIDATES = (() => {
  const set = new Set<number>();
  for (let l = 3; l <= 10; l++) set.add(l);
  for (const b of LEN_BASE) if (b > 10) set.add(b);
  return [...set].sort((a, b) => a - b);
})();

// ---------- Adler-32 (the zlib stream's trailer) ----------
function adler32(data: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < data.length; i++) {
    a += data[i];
    if (a >= 65521) a -= 65521;
    b += a;
    if (b >= 65521 * 16) b %= 65521;
  }
  return ((b % 65521) << 16 | a) >>> 0;
}

// ---------- Match finding ----------
// For every position, two match options for the parse:
//   - the longest match a hash-chain search of the 32 KiB window finds,
//   - the shortest-distance match of at least 8 bytes that search saw
//     (a short hop to a near repeat is often cheaper than the longest
//     match's far distance, and the parse prices both).
// Every position is searched: an earlier design let positions inherit a
// neighbour's match instead, which was faster but measurably weaker —
// the parse lost the fresh full-length option at most positions and the
// cost model drifted into shortened matches.
interface Matches {
  len: Uint16Array;   // longest match length at each position (0 when < 3)
  dist: Uint16Array;  // its distance
  len2: Uint16Array;  // secondary match length (0 when none)
  dist2: Uint16Array; // its (small) distance
}
function findMatches(data: Uint8Array): Matches {
  const n = data.length;
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const len = new Uint16Array(n);
  const dist = new Uint16Array(n);
  const len2 = new Uint16Array(n);
  const dist2 = new Uint16Array(n);
  const HASH_SIZE = 32768;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const chainCap = n <= 262144 ? 128 : n <= 1048576 ? 96 : 64;
  const hashAt = (i: number) =>
    (((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2]) * 0x9e3779b1 >>> 17) & (HASH_SIZE - 1);
  for (let i = 0; i < n; i++) {
    const limit = Math.min(258, n - i);
    if (limit < 3) continue;
    const h = hashAt(i);
    let p = head[h];
    let bestLen = 0, bestDist = 0;
    let cheapLen = 0, cheapDist = 0;
    let steps = chainCap;
    while (p >= 0 && steps-- > 0) {
      const d = i - p;
      if (d > 32768) break;
      // Cheap early reject: the byte at bestLen must match to do better.
      if (bestLen === 0 || data[p + bestLen] === data[i + bestLen]) {
        let l = 0;
        // Overlap is fine: the decoder rebuilds the same bytes, so the
        // comparison may run past i into the match's own territory.
        // Four bytes at a time; the lowest differing byte of a word
        // (little-endian assembly) ends the match.
        while (l + 8 <= limit) {
          const x1 = (dv.getUint32(p + l, true) ^ dv.getUint32(i + l, true)) >>> 0;
          if (x1 !== 0) { l += (31 - Math.clz32(x1 & -x1)) >> 3; l = -l - 1; break; }
          const x2 = (dv.getUint32(p + l + 4, true) ^ dv.getUint32(i + l + 4, true)) >>> 0;
          if (x2 !== 0) { l += 4 + ((31 - Math.clz32(x2 & -x2)) >> 3); l = -l - 1; break; }
          l += 8;
        }
        if (l < 0) l = -l - 1;
        else while (l + 4 <= limit) {
          const x = (dv.getUint32(p + l, true) ^ dv.getUint32(i + l, true)) >>> 0;
          if (x !== 0) { l += (31 - Math.clz32(x & -x)) >> 3; break; }
          l += 4;
        }
        while (l < limit && data[p + l] === data[i + l]) l++;
        if (l >= 3) {
          if (l > bestLen || (l === bestLen && d < bestDist)) { bestLen = l; bestDist = d; }
          if (l >= 8 && (cheapDist === 0 || d < cheapDist)) { cheapLen = l; cheapDist = d; }
          if (bestLen >= limit) break;
          if (bestLen >= 128) steps = Math.min(steps, 4);
          else if (bestLen >= 32) steps = Math.min(steps, 12);
        }
      }
      p = prev[p];
    }
    if (bestLen >= 3) {
      len[i] = bestLen; dist[i] = bestDist;
      if (cheapDist !== 0 && cheapDist < bestDist) { len2[i] = cheapLen; dist2[i] = cheapDist; }
    }
    prev[i] = head[h];
    head[h] = i;
  }
  return { len, dist, len2, dist2 };
}

// ---------- Symbol statistics and costs ----------
// An LZ77 sequence is kept as parallel arrays: for each symbol, either a
// literal (len 0, dist = the byte) or a match (len >= 3, dist its distance).
interface LzSeq {
  count: number;
  len: Uint16Array;  // 0 = literal
  dist: Uint16Array; // literal byte, or match distance
}
function seqStats(seq: LzSeq, litFreq: Float64Array, distFreq: Float64Array) {
  litFreq.fill(0); distFreq.fill(0);
  for (let s = 0; s < seq.count; s++) {
    const l = seq.len[s];
    if (l === 0) litFreq[seq.dist[s]]++;
    else { litFreq[257 + LEN_CODE[l]]++; distFreq[DIST_CODE[seq.dist[s]]]++; }
  }
  litFreq[256] = 1; // end of block
}
function costsOf(freq: Float64Array, size: number, out: Float64Array) {
  let total = 0;
  for (let i = 0; i < size; i++) total += freq[i];
  const logTotal = Math.log2(total);
  for (let i = 0; i < size; i++) {
    out[i] = freq[i] > 0 ? logTotal - Math.log2(freq[i]) : logTotal + 16;
  }
}

// ---------- The shortest-path parse ----------
// Parses data[start..end) under the given cost model; matches may reach
// back anywhere in the window before their position (a block boundary
// does not reset the deflate window), but never past `end`.
function optimalParse(
  data: Uint8Array, m: Matches,
  litCost: Float64Array, lenCost: Float64Array, distCost: Float64Array,
  start = 0, end = data.length,
): LzSeq {
  const n = end - start;
  const costs = new Float64Array(n + 1).fill(Infinity);
  // How each position was reached at its best price: the position before
  // it, the match length used (0 = a literal step) and the match distance.
  const prevPos = new Int32Array(n + 1);
  const prevLen = new Uint16Array(n + 1);
  const prevDist = new Uint16Array(n + 1);
  costs[0] = 0;
  for (let li = 0; li < n; li++) {
    const i = start + li;
    const ci = costs[li];
    if (ci === Infinity) continue;
    // Literal.
    const cl = ci + litCost[data[i]];
    if (cl < costs[li + 1]) { costs[li + 1] = cl; prevPos[li + 1] = li; prevLen[li + 1] = 0; prevDist[li + 1] = 0; }
    // Matches: try both the longest and the cheap secondary.
    for (let which = 0; which < 2; which++) {
      const ml0 = which === 0 ? m.len[i] : m.len2[i];
      if (ml0 < 3) continue;
      const ml = Math.min(ml0, n - li);
      const md = which === 0 ? m.dist[i] : m.dist2[i];
      const dc = distCost[md];
      // Candidate lengths: the code-boundary set up to ml, plus ml and ml-1.
      for (let k = 0; k < LEN_CANDIDATES.length; k++) {
        const l = LEN_CANDIDATES[k];
        if (l > ml) break;
        const c = ci + lenCost[l] + dc;
        if (c < costs[li + l]) { costs[li + l] = c; prevPos[li + l] = li; prevLen[li + l] = l; prevDist[li + l] = md; }
      }
      if (ml >= 3 && LEN_CANDIDATES[LEN_CANDIDATES.length - 1] !== ml) {
        const c = ci + lenCost[ml] + dc;
        if (c < costs[li + ml]) { costs[li + ml] = c; prevPos[li + ml] = li; prevLen[li + ml] = ml; prevDist[li + ml] = md; }
      }
      if (ml - 1 >= 3) {
        const l = ml - 1;
        const c = ci + lenCost[l] + dc;
        if (c < costs[li + l]) { costs[li + l] = c; prevPos[li + l] = li; prevLen[li + l] = l; prevDist[li + l] = md; }
      }
    }
  }
  // Backtrack from the end through the recorded predecessors.
  const revLen: number[] = [];
  const revDist: number[] = [];
  let j = n;
  while (j > 0) {
    const l = prevLen[j];
    if (l === 0) { revLen.push(0); revDist.push(data[start + j - 1]); j -= 1; }
    else { revLen.push(l); revDist.push(prevDist[j]); j = prevPos[j]; }
  }
  const count = revLen.length;
  const len = new Uint16Array(count);
  const dist = new Uint16Array(count);
  for (let i = 0; i < count; i++) { len[i] = revLen[count - 1 - i]; dist[i] = revDist[count - 1 - i]; }
  return { count, len, dist };
}

// A quick lazy-greedy parse, used only to seed the first cost model.
function greedyParse(data: Uint8Array, m: Matches): LzSeq {
  const n = data.length;
  const lens: number[] = [];
  const dists: number[] = [];
  let i = 0;
  while (i < n) {
    const l = m.len[i];
    if (l >= 3) {
      if (i + 1 < n && m.len[i + 1] > l) { lens.push(0); dists.push(data[i]); i++; continue; }
      lens.push(l); dists.push(m.dist[i]); i += l;
    } else { lens.push(0); dists.push(data[i]); i++; }
  }
  return { count: lens.length, len: new Uint16Array(lens), dist: new Uint16Array(dists) };
}

// ---------- Length-limited Huffman code lengths (package-merge) ----------
// Optimal lengths for `freq` (indices with freq 0 get length 0), no length
// over maxBits. Implements the package-merge algorithm: symbols sorted by
// weight are repeatedly packaged (adjacent pairs summed) and re-merged with
// the leaves; a symbol's length is how many of the first 2n-2 items of the
// final list contain it.
function limitedLengths(freq: ArrayLike<number>, maxBits: number): Int32Array {
  const n = freq.length;
  const lengths = new Int32Array(n);
  const leaves: { w: number; syms: number[] }[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) leaves.push({ w: freq[i], syms: [i] });
  if (leaves.length === 0) return lengths;
  if (leaves.length === 1) { lengths[leaves[0].syms[0]] = 1; return lengths; }
  leaves.sort((a, b) => a.w - b.w);
  let list = leaves;
  for (let level = 1; level < maxBits; level++) {
    const packaged: { w: number; syms: number[] }[] = [];
    for (let i = 0; i + 1 < list.length; i += 2) {
      packaged.push({ w: list[i].w + list[i + 1].w, syms: list[i].syms.concat(list[i + 1].syms) });
    }
    // Merge leaves and packages by weight; a leaf wins a tie.
    const merged: { w: number; syms: number[] }[] = [];
    let a = 0, b = 0;
    while (a < leaves.length || b < packaged.length) {
      if (b >= packaged.length || (a < leaves.length && leaves[a].w <= packaged[b].w)) merged.push(leaves[a++]);
      else merged.push(packaged[b++]);
    }
    list = merged;
  }
  const take = Math.min(list.length, 2 * leaves.length - 2);
  for (let i = 0; i < take; i++) for (const s of list[i].syms) lengths[s]++;
  return lengths;
}
// Kraft sum check used by callers to fall back safely: sum of 2^-len == 1.
function kraftIsOne(lengths: Int32Array): boolean {
  let sum = 0;
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) sum += Math.pow(2, -lengths[i]);
  return Math.abs(sum - 1) < 1e-9;
}

// ---------- Exact block sizing and encoding ----------
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// Run-length encode a code-length sequence (values 0..15) into the symbols
// of the dynamic header: literal lengths, 16 (repeat previous 3..6),
// 17 (repeat zero 3..10), 18 (repeat zero 11..138). Returns symbols with
// their extra-bit values, and the frequency of each header symbol 0..18.
function rleLengths(seq: number[]): { syms: number[]; extra: number[]; freq: Float64Array } {
  const syms: number[] = [];
  const extra: number[] = [];
  const freq = new Float64Array(19);
  const emit = (s: number, e: number) => { syms.push(s); extra.push(e); freq[s]++; };
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); emit(18, take - 11); r -= take; }
      while (r >= 3) { const take = Math.min(r, 10); emit(17, take - 3); r -= take; }
      while (r > 0) { emit(0, 0); r--; }
    } else {
      emit(v, 0);
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); emit(16, take - 3); r -= take; }
      while (r > 0) { emit(v, 0); r--; }
    }
    i += run;
  }
  return { syms, extra, freq };
}
interface BlockPlan {
  bits: number;          // exact encoded size of the block, header included
  dynamic: boolean;
  litLengths: Int32Array; distLengths: Int32Array;
  hlit: number; hdist: number; hclen: number;
  clLengths: Int32Array; rleSyms: number[]; rleExtra: number[];
}
// Price one block holding seq[from..to): its own Huffman tables (dynamic,
// exactly as it would be written) against the fixed tables; keep the plan
// of the smaller. Falls back to fixed if the dynamic lengths misbehave.
function planBlock(seq: LzSeq, from: number, to: number): BlockPlan {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(32);
  let dataBitsFixed = 0;
  const fixedLit = (s: number) => (s <= 143 ? 8 : s <= 255 ? 9 : s <= 279 ? 7 : 8);
  for (let s = from; s < to; s++) {
    const l = seq.len[s];
    if (l === 0) { litFreq[seq.dist[s]]++; dataBitsFixed += fixedLit(seq.dist[s]); }
    else {
      const lc = LEN_CODE[l];
      litFreq[257 + lc]++;
      distFreq[DIST_CODE[seq.dist[s]]]++;
      dataBitsFixed += fixedLit(257 + lc) + LEN_SYM_EXTRA[l] + 5 + DIST_SYM_EXTRA[seq.dist[s]];
    }
  }
  litFreq[256]++; dataBitsFixed += fixedLit(256);
  const fixedPlan: BlockPlan = {
    bits: 3 + dataBitsFixed, dynamic: false,
    litLengths: new Int32Array(288), distLengths: new Int32Array(32),
    hlit: 0, hdist: 0, hclen: 0, clLengths: new Int32Array(19), rleSyms: [], rleExtra: [],
  };
  // Dynamic tables.
  const litLengths = limitedLengths(litFreq, 15);
  // A block must name at least two distance codes when it uses any match.
  let distLengths = limitedLengths(distFreq, 15);
  let usedDist = 0, lastDist = -1;
  for (let i = 0; i < 32; i++) if (distFreq[i] > 0) { usedDist++; lastDist = i; }
  if (usedDist === 1) { // give an unused neighbour a length too
    const other = lastDist === 0 ? 1 : 0;
    distFreq[other] = 1; // phantom: priced into the table, never emitted
    distLengths = limitedLengths(distFreq, 15);
  }
  if (!kraftIsOne(litLengths) || (usedDist > 0 && !kraftIsOne(distLengths))) return fixedPlan;
  let hlit = 288;
  while (hlit > 257 && litLengths[hlit - 1] === 0) hlit--;
  let hdist = 32;
  while (hdist > 1 && distLengths[hdist - 1] === 0) hdist--;
  const lenSeq: number[] = [];
  for (let i = 0; i < hlit; i++) lenSeq.push(litLengths[i]);
  for (let i = 0; i < hdist; i++) lenSeq.push(distLengths[i]);
  const rle = rleLengths(lenSeq);
  const clLengths = limitedLengths(rle.freq, 7);
  if (!kraftIsOne(clLengths) && rle.freq.some((f) => f > 0)) {
    // A degenerate header (one distinct symbol) still encodes: length 1.
    // kraftIsOne fails only in that case; guard by checking symbol count.
    let distinct = 0;
    for (let i = 0; i < 19; i++) if (rle.freq[i] > 0) distinct++;
    if (distinct > 1) return fixedPlan;
  }
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  let headerBits = 3 + 14 + hclen * 3;
  for (let i = 0; i < rle.syms.length; i++) {
    const s = rle.syms[i];
    headerBits += clLengths[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  }
  let dataBits = 0;
  for (let s = 0; s < 288; s++) if (litFreq[s] > 0) dataBits += litFreq[s] * litLengths[s];
  for (let s = from; s < to; s++) {
    const l = seq.len[s];
    if (l !== 0) dataBits += LEN_SYM_EXTRA[l] + distLengths[DIST_CODE[seq.dist[s]]] + DIST_SYM_EXTRA[seq.dist[s]];
  }
  const dynBits = headerBits + dataBits;
  if (dynBits >= fixedPlan.bits) return fixedPlan;
  return {
    bits: dynBits, dynamic: true, litLengths, distLengths,
    hlit, hdist, hclen, clLengths, rleSyms: rle.syms, rleExtra: rle.extra,
  };
}

// ---------- Bit-level output ----------
class BitWriter {
  bytes: number[] = [];
  buf = 0; nbits = 0;
  bits(v: number, count: number) {
    this.buf |= (v >>> 0) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) { this.bytes.push(this.buf & 255); this.buf >>>= 8; this.nbits -= 8; }
  }
  code(codeValue: number, count: number) { // Huffman codes go out MSB-first
    let rev = 0;
    for (let i = 0; i < count; i++) rev = (rev << 1) | ((codeValue >>> i) & 1);
    this.bits(rev, count);
  }
  align() { if (this.nbits > 0) { this.bytes.push(this.buf & 255); this.buf = 0; this.nbits = 0; } }
}
function canonicalCodes(lengths: Int32Array): Int32Array {
  const codes = new Int32Array(lengths.length);
  const blCount = new Int32Array(16);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) codes[i] = next[lengths[i]]++;
  return codes;
}
function writeBlock(w: BitWriter, seq: LzSeq, from: number, to: number, plan: BlockPlan, last: boolean) {
  w.bits(last ? 1 : 0, 1);
  if (!plan.dynamic) {
    w.bits(1, 2); // fixed
    const litLengths = new Int32Array(288);
    for (let i = 0; i < 288; i++) litLengths[i] = i <= 143 ? 8 : i <= 255 ? 9 : i <= 279 ? 7 : 8;
    const distLengths = new Int32Array(32).fill(5);
    const litCodes = canonicalCodes(litLengths);
    const distCodes = canonicalCodes(distLengths);
    for (let s = from; s < to; s++) {
      const l = seq.len[s];
      if (l === 0) w.code(litCodes[seq.dist[s]], litLengths[seq.dist[s]]);
      else {
        const sym = 257 + LEN_CODE[l];
        w.code(litCodes[sym], litLengths[sym]);
        if (LEN_SYM_EXTRA[l] > 0) w.bits(l - LEN_BASE[LEN_CODE[l]], LEN_SYM_EXTRA[l]);
        const dsym = DIST_CODE[seq.dist[s]];
        w.code(distCodes[dsym], distLengths[dsym]);
        if (DIST_SYM_EXTRA[seq.dist[s]] > 0) w.bits(seq.dist[s] - DIST_BASE[dsym], DIST_SYM_EXTRA[seq.dist[s]]);
      }
    }
    w.code(litCodes[256], litLengths[256]);
    return;
  }
  w.bits(2, 2); // dynamic
  w.bits(plan.hlit - 257, 5);
  w.bits(plan.hdist - 1, 5);
  w.bits(plan.hclen - 4, 4);
  const clCodes = canonicalCodes(plan.clLengths);
  for (let i = 0; i < plan.hclen; i++) w.bits(plan.clLengths[CL_ORDER[i]], 3);
  for (let i = 0; i < plan.rleSyms.length; i++) {
    const s = plan.rleSyms[i];
    w.code(clCodes[s], plan.clLengths[s]);
    if (s === 16) w.bits(plan.rleExtra[i], 2);
    else if (s === 17) w.bits(plan.rleExtra[i], 3);
    else if (s === 18) w.bits(plan.rleExtra[i], 7);
  }
  const litCodes = canonicalCodes(plan.litLengths);
  const distCodes = canonicalCodes(plan.distLengths);
  for (let s = from; s < to; s++) {
    const l = seq.len[s];
    if (l === 0) w.code(litCodes[seq.dist[s]], plan.litLengths[seq.dist[s]]);
    else {
      const sym = 257 + LEN_CODE[l];
      w.code(litCodes[sym], plan.litLengths[sym]);
      if (LEN_SYM_EXTRA[l] > 0) w.bits(l - LEN_BASE[LEN_CODE[l]], LEN_SYM_EXTRA[l]);
      const dsym = DIST_CODE[seq.dist[s]];
      w.code(distCodes[dsym], plan.distLengths[dsym]);
      if (DIST_SYM_EXTRA[seq.dist[s]] > 0) w.bits(seq.dist[s] - DIST_BASE[dsym], DIST_SYM_EXTRA[seq.dist[s]]);
    }
  }
  w.code(litCodes[256], plan.litLengths[256]);
}

// ---------- Sequence helpers and block-boundary choice ----------
function subseq(seq: LzSeq, from: number, to: number): LzSeq {
  return { count: to - from, len: seq.len.slice(from, to), dist: seq.dist.slice(from, to) };
}
function concatSeqs(parts: LzSeq[]): LzSeq {
  let count = 0;
  for (const p of parts) count += p.count;
  const len = new Uint16Array(count);
  const dist = new Uint16Array(count);
  let at = 0;
  for (const p of parts) { len.set(p.len, at); dist.set(p.dist, at); at += p.count; }
  return { count, len, dist };
}
// Greedy block boundaries over a sequence: start from one block and
// repeatedly apply the single split — over a coarse candidate scan of
// every current block — whose exact encoded cost, headers included,
// falls the most, until no split pays or the block budget is spent.
// planBlock results are memoised per range: unchanged blocks recur
// across rounds.
function chooseBounds(seq: LzSeq): number[] {
  const total = seq.count;
  const bounds = [0, total];
  if (total < 128) return bounds;
  const planCache = new Map<string, BlockPlan>();
  const plan = (from: number, to: number): BlockPlan => {
    const key = from + ':' + to;
    let p = planCache.get(key);
    if (p === undefined) { p = planBlock(seq, from, to); planCache.set(key, p); }
    return p;
  };
  const maxBlocks = 7;
  while (bounds.length - 1 < maxBlocks) {
    let bestGain = 0, bestAt = -1, bestBlock = -1;
    for (let b = 0; b + 1 < bounds.length; b++) {
      const from = bounds[b], to = bounds[b + 1];
      const len = to - from;
      if (len < 192) continue;
      const base = plan(from, to).bits;
      const step = Math.max(8, Math.floor(len / 14));
      for (let c = from + 64; c <= to - 64; c += step) {
        const gain = base - plan(from, c).bits - plan(c, to).bits;
        if (gain > bestGain) { bestGain = gain; bestAt = c; bestBlock = b; }
      }
    }
    if (bestAt < 0) break;
    bounds.splice(bestBlock + 1, 0, bestAt);
  }
  return bounds;
}

// ---------- The squeeze itself ----------
// iterationCap, when given, overrides the size-based iteration schedule —
// callers budgeting one wall across several images use it to spend fewer
// refinement rounds on later or larger streams.
export function squeezeDeflate(data: Uint8Array, iterationCap?: number, refine = true): Uint8Array {
  const n = data.length;
  const matches = findMatches(data);
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(32);
  const litCost = new Float64Array(288);
  const distSymCost = new Float64Array(32);
  const lenCost = new Float64Array(259);
  const distCost = new Float64Array(32769);
  const scheduled = n <= 200000 ? 12 : n <= 1000000 ? 9 : n <= 2500000 ? 7 : 5;
  const iterations = iterationCap === undefined ? scheduled : Math.min(scheduled, iterationCap);
  let seq = greedyParse(data, matches);
  for (let it = 0; it < iterations; it++) {
    seqStats(seq, litFreq, distFreq);
    costsOf(litFreq, 288, litCost);
    costsOf(distFreq, 32, distSymCost);
    for (let l = 3; l <= 258; l++) lenCost[l] = litCost[257 + LEN_CODE[l]] + LEN_SYM_EXTRA[l];
    for (let d = 1; d <= 32768; d++) distCost[d] = distSymCost[DIST_CODE[d]] + DIST_SYM_EXTRA[d];
    seq = optimalParse(data, matches, litCost, lenCost, distCost);
  }
  // Per-block refinement in the manner of zopfli's squeeze iterations:
  // split the sequence at the greedy boundaries, then re-parse each
  // block's data range under that block's own symbol statistics; a block
  // keeps a re-parse only when its exact encoded size falls.
  let reusedBounds: number[] | null = null;
  if (refine) {
    const bounds0 = chooseBounds(seq);
    if (bounds0.length > 2) {
      const parts: LzSeq[] = [];
      let dataAt = 0;
      let changed = false;
      for (let b = 0; b + 1 < bounds0.length; b++) {
        let part = subseq(seq, bounds0[b], bounds0[b + 1]);
        const before = part;
        let dLen = 0;
        for (let s = 0; s < part.count; s++) dLen += part.len[s] === 0 ? 1 : part.len[s];
        if (part.count >= 256 && dLen >= 4096) {
          let bestBits = planBlock(part, 0, part.count).bits;
          const rounds = dLen < 1000000 ? 2 : 1;
          for (let round = 0; round < rounds; round++) {
            seqStats(part, litFreq, distFreq);
            costsOf(litFreq, 288, litCost);
            costsOf(distFreq, 32, distSymCost);
            for (let l = 3; l <= 258; l++) lenCost[l] = litCost[257 + LEN_CODE[l]] + LEN_SYM_EXTRA[l];
            for (let d = 1; d <= 32768; d++) distCost[d] = distSymCost[DIST_CODE[d]] + DIST_SYM_EXTRA[d];
            const reparsed = optimalParse(data, matches, litCost, lenCost, distCost, dataAt, dataAt + dLen);
            const bits = planBlock(reparsed, 0, reparsed.count).bits;
            if (bits < bestBits) { bestBits = bits; part = reparsed; } else break;
          }
        }
        parts.push(part);
        if (part !== before && part.count >= 256 && dLen >= 4096) changed = true;
        dataAt += dLen;
      }
      seq = concatSeqs(parts);
      if (!changed) reusedBounds = bounds0;
    }
  }
  const total = seq.count;
  const planWhole = planBlock(seq, 0, total);
  const splits = (reusedBounds ?? chooseBounds(seq)).slice(1, -1);
  // Encode.
  const w = new BitWriter();
  const bounds = [0, ...splits, total];
  for (let b = 0; b + 1 < bounds.length; b++) {
    const from = bounds[b], to = bounds[b + 1];
    const plan = b === 0 && splits.length === 0 ? planWhole : planBlock(seq, from, to);
    writeBlock(w, seq, from, to, plan, b + 2 === bounds.length);
  }
  w.align();
  const body = w.bytes;
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 255;
  out[out.length - 3] = (ad >>> 16) & 255;
  out[out.length - 2] = (ad >>> 8) & 255;
  out[out.length - 1] = ad & 255;
  return out;
}

// Nonogram solver: exact DP line propagation + probing + depth-first search
// with deterministic restarts. Effort is budgeted in counted line-solves,
// never by the clock, so two runs on the same set write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;

// ---------- puzzle parsing ----------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    w, h,
    rows: lines.slice(1, 1 + h).map(clue),
    cols: lines.slice(1 + h, 1 + h + w).map(clue),
  };
}

// ---------- line automaton ----------
// States (b, r): b blocks finished or in progress, r cells of block b placed.
function buildAutomaton(clue) {
  const k = clue.length;
  const offsets = [];
  let S = 0;
  for (let b = 0; b <= k; b++) { offsets.push(S); S += (b < k ? clue[b] : 0) + 1; }
  const next0 = new Int16Array(S).fill(-1);
  const next1 = new Int16Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let b = 0; b <= k; b++) {
    const maxR = b < k ? clue[b] : 0;
    for (let r = 0; r <= maxR; r++) {
      const s = offsets[b] + r;
      if (r === 0) next0[s] = s;
      else if (r === clue[b]) next0[s] = offsets[b + 1];
      if (b < k && r < clue[b]) next1[s] = offsets[b] + r + 1;
      if ((b === k && r === 0) || (b === k - 1 && r === clue[b])) accept[s] = 1;
    }
  }
  const pred0 = Array.from({ length: S }, () => []);
  const pred1 = Array.from({ length: S }, () => []);
  for (let s = 0; s < S; s++) {
    if (next0[s] >= 0) pred0[next0[s]].push(s);
    if (next1[s] >= 0) pred1[next1[s]].push(s);
  }
  const occupied = clue.reduce((a, c) => a + c, 0) + Math.max(0, k - 1);
  return { S, next0, next1, accept, start: 0, occupied, pred0, pred1 };
}

// Solve one line exactly. Stamp-based sparse DP, no allocation per call.
// Returns 1 on contradiction; else 0 with out.changed = forced cells set.
function solveLine(cells, auto, sc, out) {
  const n = cells.length, S = auto.S;
  const { next0, next1, accept, pred0, pred1 } = auto;
  const fwdPool = sc.fwdPool, fwdLen = sc.fwdLen, bwdPool = sc.bwdPool, bwdLen = sc.bwdLen;
  const mark = sc.mark;
  // forward
  let curOff = 0, curLen = 1;
  fwdPool[0] = auto.start; fwdLen[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const stamp = ++sc.stamp;
    let nl = 0;
    const noff = (i + 1) * S;
    for (let j = 0; j < curLen; j++) {
      const s = fwdPool[curOff + j];
      if (c !== FILLED) { const t = next0[s]; if (t >= 0 && mark[t] !== stamp) { mark[t] = stamp; fwdPool[noff + nl++] = t; } }
      if (c !== EMPTY) { const t = next1[s]; if (t >= 0 && mark[t] !== stamp) { mark[t] = stamp; fwdPool[noff + nl++] = t; } }
    }
    if (!nl) return 1;
    fwdLen[i + 1] = nl;
    curOff = noff; curLen = nl;
  }
  // backward
  let bl = 0;
  const boff = n * S;
  for (let s = 0; s < S; s++) if (accept[s]) bwdPool[boff + bl++] = s;
  bwdLen[n] = bl;
  curOff = boff; curLen = bl;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    const stamp = ++sc.stamp;
    let nl = 0;
    const noff = i * S;
    for (let j = 0; j < curLen; j++) {
      const t = bwdPool[curOff + j];
      if (c !== FILLED) { const ps = pred0[t]; for (let q = 0; q < ps.length; q++) { const s = ps[q]; if (mark[s] !== stamp) { mark[s] = stamp; bwdPool[noff + nl++] = s; } } }
      if (c !== EMPTY) { const ps = pred1[t]; for (let q = 0; q < ps.length; q++) { const s = ps[q]; if (mark[s] !== stamp) { mark[s] = stamp; bwdPool[noff + nl++] = s; } } }
    }
    if (!nl) return 1;
    bwdLen[i] = nl;
    curOff = noff; curLen = nl;
  }
  // forced cells
  let changed = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] !== UNKNOWN) continue;
    const stamp = ++sc.stamp;
    const bo = (i + 1) * S;
    for (let j = 0; j < bwdLen[i + 1]; j++) mark[bwdPool[bo + j]] = stamp;
    let can0 = false, can1 = false;
    const fo = i * S;
    for (let j = 0; j < fwdLen[i] && !(can0 && can1); j++) {
      const s = fwdPool[fo + j];
      if (!can0) { const t = next0[s]; if (t >= 0 && mark[t] === stamp) can0 = true; }
      if (!can1) { const t = next1[s]; if (t >= 0 && mark[t] === stamp) can1 = true; }
    }
    if (!can0 && !can1) return 1;
    if (can0 && !can1) { cells[i] = EMPTY; changed++; }
    else if (can1 && !can0) { cells[i] = FILLED; changed++; }
  }
  out.changed = changed;
  return 0;
}

function xoshiro(seed) {
  let s = seed >>> 0 || 1;
  return () => { s ^= s << 13; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s / 4294967296; };
}

// ---------- solver ----------
class Solver {
  constructor(p) {
    this.p = p;
    this.rowAuto = p.rows.map(buildAutomaton);
    this.colAuto = p.cols.map(buildAutomaton);
    const maxS = Math.max(...this.rowAuto.map(a => a.S), ...this.colAuto.map(a => a.S));
    const maxN = Math.max(p.w, p.h);
    this.sc = {
      fwdPool: new Int16Array((maxN + 1) * maxS),
      bwdPool: new Int16Array((maxN + 1) * maxS),
      fwdLen: new Int32Array(maxN + 1), bwdLen: new Int32Array(maxN + 1),
      mark: new Int32Array(maxS), stamp: 0,
      cntF: new Float64Array((maxN + 1) * maxS), cntB: new Float64Array((maxN + 1) * maxS),
      fVal: new Float64Array((maxN + 1) * maxS), bVal: new Float64Array((maxN + 1) * maxS),
      bMark2: new Int32Array((maxN + 1) * maxS), stampB: 0, msgBuf: new Float64Array(maxN),
    };
    this.line = new Int8Array(maxN);
    this.out = { changed: 0 };
    this.work = 0;
    this.budget = Infinity;
    this.nodes = 0;
    this.nodeCap = Infinity;
    this.restart = 0;
    this.best = null; this.bestUnk = Infinity;
  }

  unknowns(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // Propagate seeded by dirty rows/cols (boolean arrays; null = all).
  propagate(grid, rowQ, colQ) {
    const { w, h } = this.p;
    const stack = [];
    const inStack = new Uint8Array(h + w);
    if (rowQ === null) { for (let y = 0; y < h; y++) { stack.push(y); inStack[y] = 1; } }
    else for (let y = 0; y < h; y++) if (rowQ[y]) { stack.push(y); inStack[y] = 1; }
    if (colQ === null) { for (let x = 0; x < w; x++) { stack.push(h + x); inStack[h + x] = 1; } }
    else for (let x = 0; x < w; x++) if (colQ[x]) { stack.push(h + x); inStack[h + x] = 1; }
    while (stack.length) {
      const item = stack.pop();
      inStack[item] = 0;
      if (++this.work > Math.min(this.budget, this.probeLimit ?? Infinity)) return 'budget';
      if (item < h) {
        const y = item;
        const line = this.line.subarray(0, w);
        for (let x = 0; x < w; x++) line[x] = grid[y * w + x];
        if (solveLine(line, this.rowAuto[y], this.sc, this.out)) return 'contradiction';
        if (this.out.changed) {
          for (let x = 0; x < w; x++) {
            const v = line[x];
            if (v !== grid[y * w + x]) {
              grid[y * w + x] = v;
              if (!inStack[h + x]) { inStack[h + x] = 1; stack.push(h + x); }
            }
          }
        }
      } else {
        const x = item - h;
        const line = this.line.subarray(0, h);
        for (let y = 0; y < h; y++) line[y] = grid[y * w + x];
        if (solveLine(line, this.colAuto[x], this.sc, this.out)) return 'contradiction';
        if (this.out.changed) {
          for (let y = 0; y < h; y++) {
            const v = line[y];
            if (v !== grid[y * w + x]) {
              grid[y * w + x] = v;
              if (!inStack[y]) { inStack[y] = 1; stack.push(y); }
            }
          }
        }
      }
    }
    return grid.includes(UNKNOWN) ? 'stuck' : 'solved';
  }

  seedFor(idx) {
    const { w, h } = this.p;
    const rq = new Array(h).fill(false), cq = new Array(w).fill(false);
    rq[(idx / w) | 0] = true; cq[idx % w] = true;
    return [rq, cq];
  }

  probe(grid, idx, cap = 250) {
    const res = {};
    const baseUnk = this.unknowns(grid);
    for (const [key, val] of [['f', FILLED], ['e', EMPTY]]) {
      const trial = grid.slice();
      trial[idx] = val;
      const [rq, cq] = this.seedFor(idx);
      this.probeLimit = this.work + cap;
      let status = this.propagate(trial, rq, cq);
      this.probeLimit = Infinity;
      if (status === 'budget' && this.work <= this.budget) status = 'stuck'; // probe cap, not global
      res[key] = { status, grid: trial, gain: status === 'contradiction' ? -1 : baseUnk - this.unknowns(trial) };
    }
    return res;
  }

  // Lines ranked by tightness: unknowns first, then free slack.
  rankedLines(grid) {
    const { w, h } = this.p;
    const lines = [];
    for (let y = 0; y < h; y++) {
      let unk = 0;
      for (let x = 0; x < w; x++) if (grid[y * w + x] === UNKNOWN) unk++;
      if (unk) lines.push({ isCol: 0, idx: y, unk, score: unk * 100 + (w - this.rowAuto[y].occupied) });
    }
    for (let x = 0; x < w; x++) {
      let unk = 0;
      for (let y = 0; y < h; y++) if (grid[y * w + x] === UNKNOWN) unk++;
      if (unk) lines.push({ isCol: 1, idx: x, unk, score: unk * 100 + (h - this.colAuto[x].occupied) });
    }
    lines.sort((a, b) => a.score - b.score || a.isCol - b.isCol || a.idx - b.idx);
    return lines;
  }

  lineCells(grid, line) {
    const { w, h } = this.p;
    const cells = [];
    if (!line.isCol) { for (let x = 0; x < w; x++) { const i = line.idx * w + x; if (grid[i] === UNKNOWN) cells.push(i); } }
    else { for (let y = 0; y < h; y++) { const i = y * w + line.idx; if (grid[i] === UNKNOWN) cells.push(i); } }
    return cells;
  }

  // Deterministic per-restart shuffle key for tie-breaking.
  hashKey(idx) {
    let x = (idx * 2654435761 + this.restart * 2246822519) >>> 0;
    x ^= x >> 13; x = (x * 3266489917) >>> 0; x ^= x >> 16;
    return x;
  }

  // Extract a line's cells from the grid into this.line.
  extract(grid, line) {
    const { w, h } = this.p;
    if (!line.isCol) { const out = this.line.subarray(0, w); out.set(grid.subarray(line.idx * w, line.idx * w + w)); return out; }
    const out = this.line.subarray(0, h);
    for (let y = 0; y < h; y++) out[y] = grid[y * w + line.idx];
    return out;
  }

  autoOf(line) { return line.isCol ? this.colAuto[line.idx] : this.rowAuto[line.idx]; }

  // Placement counts (capped), sparse forward/backward over the automaton.
  // Fills sc.cntF/cntB + active lists; returns total placements (capped).
  countDP(cells, auto) {
    const n = cells.length, S = auto.S, CAP = 1e12;
    const { next0, next1, accept, pred0, pred1 } = auto;
    const sc = this.sc;
    const F = sc.cntF, B = sc.cntB;
    const fwdPool = sc.fwdPool, fwdLen = sc.fwdLen, bwdPool = sc.bwdPool, bwdLen = sc.bwdLen, mark = sc.mark;
    fwdPool[0] = auto.start; fwdLen[0] = 1; F[auto.start] = 1;
    let curOff = 0, curLen = 1;
    for (let i = 0; i < n; i++) {
      const c = cells[i];
      const stamp = ++sc.stamp;
      const noff = (i + 1) * S;
      let nl = 0;
      for (let j = 0; j < curLen; j++) {
        const s = fwdPool[curOff + j];
        const v = F[i * S + s];
        if (c !== FILLED) { const t = next0[s]; if (t >= 0) { if (mark[t] !== stamp) { mark[t] = stamp; F[noff + t] = 0; fwdPool[noff + nl++] = t; } F[noff + t] = Math.min(CAP, F[noff + t] + v); } }
        if (c !== EMPTY) { const t = next1[s]; if (t >= 0) { if (mark[t] !== stamp) { mark[t] = stamp; F[noff + t] = 0; fwdPool[noff + nl++] = t; } F[noff + t] = Math.min(CAP, F[noff + t] + v); } }
      }
      fwdLen[i + 1] = nl; curOff = noff; curLen = nl;
      if (!nl) return 0;
    }
    let total = 0, bl = 0;
    const boff = n * S;
    const callStamp = ++sc.stampB;
    for (let j = 0; j < curLen; j++) {
      const s = fwdPool[curOff + j];
      if (accept[s]) { total = Math.min(CAP, total + F[boff + s]); B[boff + s] = 1; bwdPool[boff + bl++] = s; sc.bMark2[boff + s] = callStamp; }
    }
    if (!bl) return 0;
    bwdLen[n] = bl;
    for (let i = n - 1; i >= 0; i--) {
      const c = cells[i];
      const stamp = ++sc.stamp;
      const ioff = i * S, noff = (i + 1) * S;
      let nl = 0;
      const consider = (s) => {
        if (mark[s] === stamp) return;
        mark[s] = stamp;
        let v = 0;
        if (c !== FILLED) { const t = next0[s]; if (t >= 0 && sc.bMark2[noff + t] === callStamp) v += B[noff + t]; }
        if (c !== EMPTY) { const t = next1[s]; if (t >= 0 && sc.bMark2[noff + t] === callStamp) v += B[noff + t]; }
        B[ioff + s] = Math.min(CAP, v);
        if (v > 0) { bwdPool[ioff + nl++] = s; sc.bMark2[ioff + s] = callStamp; }
      };
      for (let j = 0; j < bwdLen[i + 1]; j++) {
        const t = bwdPool[noff + j];
        if (c !== FILLED) for (const s of pred0[t]) consider(s);
        if (c !== EMPTY) for (const s of pred1[t]) consider(s);
      }
      bwdLen[i] = nl;
      if (!nl) return 0;
    }
    this.countStamp = callStamp;
    return total;
  }

  // Per-cell filled-count marginals (after countDP). Returns P(filled)
  // estimates in [0,1] (capped counts, ratios only).
  marginals(cells, auto, total) {
    const n = cells.length, S = auto.S;
    const { next0, next1 } = auto;
    const sc = this.sc;
    const F = sc.cntF, B = sc.cntB;
    const p = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      const c = cells[i];
      if (c === FILLED) { p[i] = 1; continue; }
      if (c === EMPTY) { p[i] = 0; continue; }
      let fCount = 0, eCount = 0;
      const ioff = i * S, noff = (i + 1) * S;
      for (let j = 0; j < sc.fwdLen[i]; j++) {
        const s = sc.fwdPool[ioff + j];
        const fv = F[ioff + s];
        const t1 = next1[s]; if (t1 >= 0 && sc.bMark2[noff + t1] === this.countStamp) fCount += fv * B[noff + t1];
        const t0 = next0[s]; if (t0 >= 0 && sc.bMark2[noff + t0] === this.countStamp) eCount += fv * B[noff + t0];
      }
      p[i] = fCount + eCount > 0 ? fCount / (fCount + eCount) : 0.5;
    }
    return p;
  }

  // Enumerate up to `cap` placements (as Int8Array 0/1 lines).
  enumerate(cells, auto, cap) {
    const n = cells.length;
    const { next0, next1, accept } = auto;
    const out = [];
    const cur = new Int8Array(n);
    const dfs = (i, s) => {
      if (out.length >= cap) return;
      if (i === n) { if (accept[s]) out.push(cur.slice()); return; }
      const c = cells[i];
      if (c !== EMPTY) { const t = next1[s]; if (t >= 0) { cur[i] = 1; dfs(i + 1, t); } }
      if (c !== FILLED) { const t = next0[s]; if (t >= 0) { cur[i] = 0; dfs(i + 1, t); } }
    };
    dfs(0, auto.start);
    return out;
  }

  // Full verification: every line consistent and no unknowns.
  verify(grid) {
    const chk = grid.slice();
    return this.propagate(chk, null, null) === 'solved' ? chk : null;
  }


  // Weighted line DP for belief propagation: w1[i] = incoming P(filled)
  // from the perpendicular direction. Returns this line's outgoing messages
  // (own weight excluded), or null if the line is impossible.
  lineMessages(w1, known, auto) {
    const n = w1.length, S = auto.S;
    const { next0, next1, accept, pred0, pred1 } = auto;
    const sc = this.sc;
    const F = sc.fVal, B = sc.bVal;
    const fwdPool = sc.fwdPool, fwdLen = sc.fwdLen, bwdPool = sc.bwdPool, bwdLen = sc.bwdLen, mark = sc.mark;
    // forward (sparse)
    fwdPool[0] = auto.start; fwdLen[0] = 1; F[auto.start] = 1;
    let curOff = 0, curLen = 1;
    for (let i = 0; i < n; i++) {
      const a1 = known[i] === EMPTY ? 0 : w1[i], a0 = known[i] === FILLED ? 0 : 1 - w1[i];
      const stamp = ++sc.stamp;
      const noff = (i + 1) * S;
      let nl = 0;
      for (let j = 0; j < curLen; j++) {
        const s = fwdPool[curOff + j];
        const v = F[i * S + s];
        if (a0) { const t = next0[s]; if (t >= 0) { if (mark[t] !== stamp) { mark[t] = stamp; F[noff + t] = 0; fwdPool[noff + nl++] = t; } F[noff + t] += v * a0; } }
        if (a1) { const t = next1[s]; if (t >= 0) { if (mark[t] !== stamp) { mark[t] = stamp; F[noff + t] = 0; fwdPool[noff + nl++] = t; } F[noff + t] += v * a1; } }
      }
      if (!nl) return null;
      let sum = 0;
      for (let j = 0; j < nl; j++) sum += F[noff + fwdPool[noff + j]];
      if (sum === 0) return null;
      for (let j = 0; j < nl; j++) F[noff + fwdPool[noff + j]] /= sum;
      fwdLen[i + 1] = nl; curOff = noff; curLen = nl;
    }
    // backward (sparse via predecessors)
    let bl = 0;
    const boff = n * S;
    let anyAccept = false;
    for (let j = 0; j < curLen; j++) {
      const s = fwdPool[curOff + j];
      if (accept[s]) { B[boff + s] = 1; bwdPool[boff + bl++] = s; anyAccept = true; }
    }
    if (!anyAccept) return null;
    bwdLen[n] = bl;
    const callStamp = ++sc.stampB;
    for (let j = 0; j < bl; j++) sc.bMark2[boff + bwdPool[boff + j]] = callStamp;
    for (let i = n - 1; i >= 0; i--) {
      const a1 = known[i] === EMPTY ? 0 : w1[i], a0 = known[i] === FILLED ? 0 : 1 - w1[i];
      const stamp = ++sc.stamp;
      const ioff = i * S, noff = (i + 1) * S;
      let nl = 0;
      const consider = (s) => {
        if (mark[s] === stamp) return;
        mark[s] = stamp;
        let v = 0;
        if (a0) { const t = next0[s]; if (t >= 0 && sc.bMark2[noff + t] === callStamp) v += a0 * B[noff + t]; }
        if (a1) { const t = next1[s]; if (t >= 0 && sc.bMark2[noff + t] === callStamp) v += a1 * B[noff + t]; }
        B[ioff + s] = v;
        if (v > 0) bwdPool[ioff + nl++] = s;
      };
      for (let j = 0; j < bwdLen[i + 1]; j++) {
        const t = bwdPool[noff + j];
        if (a0) for (const s of pred0[t]) consider(s);
        if (a1) for (const s of pred1[t]) consider(s);
      }
      if (!nl) return null;
      let sum = 0;
      for (let j = 0; j < nl; j++) sum += B[ioff + bwdPool[ioff + j]];
      if (sum === 0) return null;
      for (let j = 0; j < nl; j++) { B[ioff + bwdPool[ioff + j]] /= sum; sc.bMark2[ioff + bwdPool[ioff + j]] = callStamp; }
      bwdLen[i] = nl;
    }
    const msg = sc.msgBuf.subarray(0, n);
    for (let i = 0; i < n; i++) {
      if (known[i] === FILLED) { msg[i] = 1; continue; }
      if (known[i] === EMPTY) { msg[i] = 0; continue; }
      let m1 = 0, m0 = 0;
      const ioff = i * S, noff = (i + 1) * S;
      for (let j = 0; j < fwdLen[i]; j++) {
        const s = fwdPool[ioff + j];
        const fv = F[ioff + s];
        const t1 = next1[s]; if (t1 >= 0 && sc.bMark2[noff + t1] === callStamp) m1 += fv * B[noff + t1];
        const t0 = next0[s]; if (t0 >= 0 && sc.bMark2[noff + t0] === callStamp) m0 += fv * B[noff + t0];
      }
      msg[i] = m1 + m0 > 0 ? m1 / (m1 + m0) : 0.5;
    }
    return msg;
  }

  // Run BP iterations (no decimation) and return per-cell P(filled) beliefs.
  computeBeliefs(grid, seed, iters) {
    const { w, h } = this.p;
    const rand = xoshiro(seed);
    const mr = new Float64Array(w * h), mc = new Float64Array(w * h);
    for (let i = 0; i < mr.length; i++) { mr[i] = 0.5 + (rand() - 0.5) * 0.02; mc[i] = 0.5 + (rand() - 0.5) * 0.02; }
    const wLine = new Float64Array(Math.max(w, h)), kLine = new Int8Array(Math.max(w, h));
    for (let it = 0; it < iters; it++) {
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) { wLine[x] = mc[y * w + x]; kLine[x] = grid[y * w + x]; }
        const msg = this.lineMessages(wLine.subarray(0, w), kLine.subarray(0, w), this.rowAuto[y]);
        this.work += 2;
        if (!msg) return null;
        for (let x = 0; x < w; x++) mr[y * w + x] = 0.5 * mr[y * w + x] + 0.5 * msg[x];
      }
      for (let x = 0; x < w; x++) {
        for (let y = 0; y < h; y++) { wLine[y] = mr[y * w + x]; kLine[y] = grid[y * w + x]; }
        const msg = this.lineMessages(wLine.subarray(0, h), kLine.subarray(0, h), this.colAuto[x]);
        this.work += 2;
        if (!msg) return null;
        for (let y = 0; y < h; y++) mc[y * w + x] = 0.5 * mc[y * w + x] + 0.5 * msg[y];
      }
      if (this.work > this.budget) return null;
    }
    const p = new Float64Array(w * h);
    for (let i = 0; i < p.length; i++) {
      if (grid[i] === FILLED) { p[i] = 1; continue; }
      if (grid[i] === EMPTY) { p[i] = 0; continue; }
      const a = mr[i] * mc[i], b = (1 - mr[i]) * (1 - mc[i]);
      p[i] = a + b > 0 ? a / (a + b) : 0.5;
    }
    return p;
  }

  // Belief-propagation guided decimation with contradiction backtracking.
  // Returns a solved grid or null; this.bpDeepest keeps the fewest-unknown
  // consistent grid seen (a good DFS start).
  bpPhase(grid0, workLimit, seed, P) {
    const { w, h } = this.p;
    const rand = xoshiro(seed);
    const grid = grid0.slice();
    const mr = new Float64Array(w * h), mc = new Float64Array(w * h);
    for (let i = 0; i < mr.length; i++) { mr[i] = 0.5 + (rand() - 0.5) * P.jitter; mc[i] = 0.5 + (rand() - 0.5) * P.jitter; }
    const wLine = new Float64Array(Math.max(w, h)), kLine = new Int8Array(Math.max(w, h));
    const stack = [];
    const tabu = new Map();
    let backtracks = 0;
    const noteDeep = () => {
      const u = this.unknowns(grid);
      if (u < this.bpDeepestUnk) { this.bpDeepestUnk = u; this.bpDeepest = grid.slice(); }
    };
    noteDeep();
    while (this.work < workLimit) {
      for (let it = 0; it < P.bpIters && this.work < workLimit; it++) {
        for (let y = 0; y < h; y++) {
          for (let x = 0; x < w; x++) { wLine[x] = mc[y * w + x]; kLine[x] = grid[y * w + x]; }
          const msg = this.lineMessages(wLine.subarray(0, w), kLine.subarray(0, w), this.rowAuto[y]);
          this.work += 2;
          if (!msg) return null;
          for (let x = 0; x < w; x++) mr[y * w + x] = P.damping * mr[y * w + x] + (1 - P.damping) * msg[x];
        }
        for (let x = 0; x < w; x++) {
          for (let y = 0; y < h; y++) { wLine[y] = mr[y * w + x]; kLine[y] = grid[y * w + x]; }
          const msg = this.lineMessages(wLine.subarray(0, h), kLine.subarray(0, h), this.colAuto[x]);
          this.work += 2;
          if (!msg) return null;
          for (let y = 0; y < h; y++) mc[y * w + x] = P.damping * mc[y * w + x] + (1 - P.damping) * msg[y];
        }
      }
      const cand = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const a = mr[i] * mc[i], b = (1 - mr[i]) * (1 - mc[i]);
        let p = a + b > 0 ? a / (a + b) : 0.5;
        if (tabu.has(i)) p = tabu.get(i) === FILLED ? 0.001 : 0.999;
        cand.push({ i, p, conf: Math.abs(p - 0.5) });
      }
      if (!cand.length) return this.verify(grid);
      cand.sort((x, y) => y.conf - x.conf || x.i - y.i);
      const fix = cand.filter(c => c.p > P.thresh || c.p < 1 - P.thresh).slice(0, P.batchCap);
      const batch = fix.length ? fix : cand.slice(0, 1);
      stack.push({ grid: grid.slice(), batch });
      const rowQ = new Uint8Array(h), colQ = new Uint8Array(w);
      for (const c of batch) {
        grid[c.i] = c.p >= 0.5 ? FILLED : EMPTY;
        rowQ[(c.i / w) | 0] = 1; colQ[c.i % w] = 1;
      }
      const st = this.propagate(grid, rowQ, colQ);
      if (st === 'solved') return grid;
      if (st === 'budget') return null;
      if (st === 'contradiction') {
        let recovered = false;
        while (stack.length && backtracks < 400) {
          backtracks++;
          const entry = stack.pop();
          grid.set(entry.grid);
          let worst = entry.batch[0];
          for (const c of entry.batch) if (c.conf < worst.conf) worst = c;
          tabu.set(worst.i, worst.p >= 0.5 ? FILLED : EMPTY);
          grid[worst.i] = worst.p >= 0.5 ? EMPTY : FILLED;
          const [rq, cq] = this.seedFor(worst.i);
          const st2 = this.propagate(grid, rq, cq);
          if (st2 === 'solved') return grid;
          if (st2 === 'stuck') {
            recovered = true;
            for (let i = 0; i < mr.length; i++) { mr[i] = 0.5 + (rand() - 0.5) * P.jitter; mc[i] = 0.5 + (rand() - 0.5) * P.jitter; }
            break;
          }
          if (st2 === 'budget') return null;
        }
        if (!recovered) return null;
      }
      noteDeep();
    }
    return null;
  }

  // Apply a full line placement to a trial grid; returns propagate status.
  applyPlacement(grid, line, placement) {
    const { w, h } = this.p;
    const rowQ = new Uint8Array(h), colQ = new Uint8Array(w);
    if (!line.isCol) {
      rowQ[line.idx] = 1;
      for (let x = 0; x < w; x++) { const i = line.idx * w + x; const v = placement[x] ? FILLED : EMPTY; if (grid[i] !== v) { grid[i] = v; colQ[x] = 1; } }
    } else {
      colQ[line.idx] = 1;
      for (let y = 0; y < h; y++) { const i = y * w + line.idx; const v = placement[y] ? FILLED : EMPTY; if (grid[i] !== v) { grid[i] = v; rowQ[y] = 1; } }
    }
    return this.propagate(grid, rowQ, colQ);
  }

  // Search assuming grid is propagated to a fixed point ('stuck').
  search(grid) {
    if (++this.nodes > this.nodeCap) return null;
    const unk = this.unknowns(grid);
    if (unk < this.bestUnk) { this.bestUnk = unk; this.best = grid.slice(); }
    if (unk === 0) return this.verify(grid);
    for (;;) {
      const lines = this.rankedLines(grid);
      if (!lines.length) return this.verify(grid);
      // Inference probing on very tight lines only (cheap contradictions).
      let inferred = false;
      const tightCells = [];
      const seen = new Set();
      for (const line of lines) {
        if (line.unk > 4) break;
        for (const i of this.lineCells(grid, line)) if (!seen.has(i)) { seen.add(i); tightCells.push(i); }
        if (tightCells.length >= 12) break;
      }
      for (const idx of tightCells) {
        const { f, e } = this.probe(grid, idx);
        if (this.work > this.budget) return null;
        if (f.status === 'solved') return f.grid;
        if (e.status === 'solved') return e.grid;
        if (f.status === 'contradiction' && e.status === 'contradiction') return null;
        if (f.status === 'contradiction' || e.status === 'contradiction') {
          grid.set(f.status === 'contradiction' ? e.grid : f.grid);
          if (!grid.includes(UNKNOWN)) return this.verify(grid);
          inferred = true;
          break;
        }
      }
      if (inferred) continue;
      // Branch line: fewest placements among the tightest lines.
      let bestLine = null, bestCount = Infinity;
      for (const line of lines.slice(0, 6)) {
        const cells = this.extract(grid, line).slice();
        const count = this.countDP(cells, this.autoOf(line));
        this.work++;
        if (count === 0) return null;
        if (count < bestCount) { bestCount = count; bestLine = line; }
        if (this.work > this.budget) return null;
      }
      const cells = this.extract(grid, bestLine).slice();
      const auto = this.autoOf(bestLine);
      const total = this.countDP(cells, auto); this.work++;
      const marg = this.marginals(cells, auto, total);
      if (bestCount <= 24) {
        // Branch over whole placements, most marginal-consistent first.
        const placements = this.enumerate(cells, auto, 24);
        this.work += placements.length * 2;
        const scored = placements.map((pl) => {
          let score = 0, sig = 0;
          for (let i = 0; i < pl.length; i++) {
            if (cells[i] === UNKNOWN) {
              const gi = bestLine.isCol ? i * this.p.w + bestLine.idx : bestLine.idx * this.p.w + i;
              const bp = this.beliefs ? this.beliefs[gi] : marg[i];
              score += pl[i] ? bp : 1 - bp;
            }
            sig = (sig * 31 + pl[i] + 1) >>> 0;
          }
          return { pl, score, key: this.hashKey(sig) };
        });
        scored.sort((a, b) => b.score - a.score || a.key - b.key);
        for (const { pl } of scored) {
          const trial = grid.slice();
          this.probeLimit = this.work + 600;
          let st = this.applyPlacement(trial, bestLine, pl);
          this.probeLimit = Infinity;
          if (st === 'budget' && this.work <= this.budget) st = 'stuck';
          if (st === 'contradiction') continue;
          if (st === 'budget') return null;
          if (st === 'solved') return trial;
          const solved = this.search(trial);
          if (solved) return solved;
          if (this.work > this.budget || this.nodes > this.nodeCap) return null;
        }
        return null;
      }
      // Single-cell branch: probe the most skewed cells, branch on max impact.
      const candCells = this.lineCells(grid, bestLine);
      const ranked = candCells.map((idx) => {
        const pos = bestLine.isCol ? (idx / this.p.w) | 0 : idx % this.p.w;
        const bp = this.beliefs ? this.beliefs[idx] : marg[pos];
        return { idx, skew: Math.abs(bp - 0.5) + Math.abs(marg[pos] - 0.5), key: this.hashKey(idx) };
      }).sort((a, b) => b.skew - a.skew || a.key - b.key).slice(0, 6);
      let branch = null;
      for (const { idx } of ranked) {
        const { f, e } = this.probe(grid, idx, 250);
        if (this.work > this.budget) return null;
        if (f.status === 'solved') return f.grid;
        if (e.status === 'solved') return e.grid;
        if (f.status === 'contradiction' && e.status === 'contradiction') return null;
        if (f.status === 'contradiction' || e.status === 'contradiction') {
          grid.set(f.status === 'contradiction' ? e.grid : f.grid);
          if (!grid.includes(UNKNOWN)) return this.verify(grid);
          inferred = true;
          break;
        }
        const score = Math.min(f.gain, e.gain) * 4096 + f.gain + e.gain;
        const key = this.hashKey(idx);
        if (!branch || score > branch.score || (score === branch.score && key < branch.key)) branch = { idx, score, key, f, e };
      }
      if (inferred) continue;
      if (!branch) return null;
      const bpv = this.beliefs ? this.beliefs[branch.idx] : 0.5;
      const order = Math.abs(bpv - 0.5) > 0.25
        ? (bpv >= 0.5 ? [branch.f, branch.e] : [branch.e, branch.f])
        : (branch.f.gain >= branch.e.gain ? [branch.f, branch.e] : [branch.e, branch.f]);
      for (const side of order) {
        if (side.status === 'budget') return null;
        const solved = this.search(side.grid);
        if (solved) return solved;
        if (this.work > this.budget || this.nodes > this.nodeCap) return null;
      }
      return null;
    }
  }

  solve(budget) {
    this.budget = budget;
    this.work = 0; this.nodes = 0; this.best = null; this.bestUnk = Infinity;
    const grid0 = new Int8Array(this.p.w * this.p.h);
    const st = this.propagate(grid0, null, null);
    if (st === 'solved') return { grid: grid0, solved: true, work: this.work, nodes: this.nodes };
    if (st !== 'stuck') return { grid: grid0, solved: false, work: this.work, nodes: this.nodes };
    this.best = grid0.slice(); this.bestUnk = this.unknowns(grid0);
    // Phase 1: BP-guided decimation attempts (strong on random dense puzzles).
    this.bpDeepest = grid0.slice(); this.bpDeepestUnk = this.bestUnk;
    let seedBase = 0;
    for (const c of [...this.p.rows.flat(), ...this.p.cols.flat()]) seedBase = (seedBase * 31 + c + 7) >>> 0;
    const BP_PARAMS = [
      { jitter: 0.02, thresh: 0.99, batchCap: 30, damping: 0.5, bpIters: 10 },
      { jitter: 0.15, thresh: 0.995, batchCap: 10, damping: 0.3, bpIters: 16 },
      { jitter: 0.3, thresh: 0.98, batchCap: 5, damping: 0.7, bpIters: 6 },
      { jitter: 0.5, thresh: 0.999, batchCap: 3, damping: 0.2, bpIters: 24 },
      { jitter: 0.1, thresh: 0.97, batchCap: 15, damping: 0.5, bpIters: 12 },
      { jitter: 0.8, thresh: 0.99, batchCap: 8, damping: 0.4, bpIters: 20 },
      { jitter: 0.05, thresh: 0.995, batchCap: 20, damping: 0.6, bpIters: 8 },
      { jitter: 0.4, thresh: 0.985, batchCap: 6, damping: 0.35, bpIters: 14 },
    ];
    const bpLimit = Math.floor(budget * 0.85);
    const BP_FRAC = [0.6, 0.75, 0.85, 0.92, 0.96, 0.98, 0.995, 1.0];
    for (let a = 0; a < BP_PARAMS.length && this.work < bpLimit; a++) {
      const perAttempt = Math.floor(bpLimit * BP_FRAC[a]);
      const solved = this.bpPhase(grid0, perAttempt, seedBase + a * 99991, BP_PARAMS[a]);
      if (solved) return { grid: solved, solved: true, work: this.work, nodes: this.nodes };
    }
    // Phase 2: probing DFS with deterministic restarts. Try the deepest
    // BP grid briefly (it may contain wrong fixations), then the plain
    // propagated grid.
    const starts = [];
    if (this.bpDeepestUnk < this.bestUnk) starts.push({ grid: this.bpDeepest, until: Math.floor(budget * 0.95) });
    starts.push({ grid: grid0, until: budget });
    for (const start of starts) {
      const savedBudget = this.budget;
      this.budget = Math.min(savedBudget, start.until);
      for (let r = 0; r < 12; r++) {
        this.restart = r;
        this.nodes = 0;
        this.nodeCap = 60 * (4 ** r);
        this.beliefs = this.computeBeliefs(start.grid, seedBase + 555000 + r * 7919, 25);
        const solved = this.search(start.grid.slice());
        if (solved) return { grid: solved, solved: true, work: this.work, nodes: this.nodes };
        if (this.work > this.budget) break;
      }
      this.budget = savedBudget;
      if (this.work > this.budget) break;
    }
    return { grid: this.best ?? grid0, solved: false, work: this.work, nodes: this.nodes };
  }
}

// ---------- main ----------
export { Solver, parsePuzzle, buildAutomaton, solveLine };
if (process.env.MAKEFUN_LIB === '1') { /* library mode for local tests */ } else {
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));

// Solve smallest first so cheap wins are banked; unused budget rolls forward.
// Budgets count line-solves (deterministic), calibrated to stay well inside
// the 60-second wall on one CPU.
const order = puzzles.slice().sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h || (a.id < b.id ? -1 : 1));
const TOTAL_BUDGET = 1100000;
let spent = 0;
const answers = new Map();
for (let i = 0; i < order.length; i++) {
  const { id, p } = order[i];
  const restArea = order.slice(i).reduce((a, q) => a + q.p.w * q.p.h, 0);
  const budget = Math.floor((TOTAL_BUDGET - spent) * (p.w * p.h) / restArea);
  const solver = new Solver(p);
  const { grid, work } = solver.solve(budget);
  spent += work;
  answers.set(id, { p, grid });
}
for (const { id, p } of puzzles) {
  const { grid } = answers.get(id);
  const rows = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
}

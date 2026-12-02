// Nonogram solver, round-2 defense: line-DP propagation + root-only probing +
// trail-DFS. Soundness patch 2026-12-03: a fully known line is verified
// against its own clue by an O(n) scan in solveLine (was assumed consistent).
// Deterministic: no clock/random/env reads; search budgeted by WORK
// (line solves), so two runs write the same bytes. Budgets by puzzle SIZE:
// small/mid get the share (they can solve); large tier (60-70, measured futile)
// gets a 30k floor. A 900k global work pool caps the set's wall; once empty,
// later puzzles get a free phase (propagation + 2 probe rounds, 3k work, no DFS)
// so every instance is answered in format ('.' for unknown cells).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Global work pool (line solves); worst case ~20 s here. Free phase does not draw.
const G = { left: 900000 };

// Per-puzzle cap by max side. Caps sum (1,510k) exceeds the pool on purpose.
function capFor(W, H) {
  const m = Math.max(W, H);
  if (m <= 25) return 150000;
  if (m <= 30) return 225000;
  if (m <= 50) return 280000;
  return 30000;
}

function parse(text) {
  const lines = text.split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const rows = [];
  const cols = [];
  for (let r = 0; r < H; r++) {
    const t = (lines[1 + r] || '').trim();
    rows.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < W; c++) {
    const t = (lines[1 + H + c] || '').trim();
    cols.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  return { W, H, rows, cols };
}

class Puzzle {
  constructor(p, budget, free) {
    this.W = p.W;
    this.H = p.H;
    this.rc = p.rows;
    this.cc = p.cols;
    this.grid = new Int8Array(p.W * p.H);
    this.unknown = p.W * p.H;
    this.budget = budget;
    this.work = 0;
    this.free = free; // free phase: propagation + probing only, no DFS
    this.maxN = Math.max(p.W, p.H);
    let maxK = 0;
    for (const c of p.rows) maxK = Math.max(maxK, c.length);
    for (const c of p.cols) maxK = Math.max(maxK, c.length);
    this.maxK = maxK;
    this.pref = new Uint8Array((maxK + 1) * (this.maxN + 1));
    this.suff = new Uint8Array((maxK + 1) * (this.maxN + 1));
    this.line = new Int8Array(this.maxN);
    this.canF = new Uint8Array(this.maxN);
    this.canE = new Uint8Array(this.maxN);
    this.filledPref = new Int16Array(this.maxN + 1);
    this.emptyPref = new Int16Array(this.maxN + 1);
    this.changed = new Int16Array(this.maxN);
    // Trail of set cells, for cheap undo: cells only ever go UNKNOWN -> set
    // inside a trial, so truncating the trail restores the grid exactly.
    this.trail = new Int32Array(p.W * p.H);
    this.trailLen = 0;
    this.queue = [];
    this.inQ = new Uint8Array(p.W + p.H);
    this.qHead = 0;
    this.ru = new Int16Array(p.H).fill(p.W);
    this.cu = new Int16Array(p.W).fill(p.H);
    this.ts = new Int32Array(p.W * p.H);
    this.stamp = 0;
    this.lo = new Int16Array(p.W + p.H);
  }

  pushLine(lid) {
    if (this.inQ[lid]) return;
    this.inQ[lid] = 1;
    this.queue.push(lid);
  }

  seedAll() {
    this.qHead = 0;
    this.queue.length = 0;
    this.inQ.fill(0);
    for (let l = 0; l < this.H + this.W; l++) this.pushLine(l);
  }

  seedCell(i) {
    this.qHead = 0;
    this.queue.length = 0;
    this.inQ.fill(0);
    const r = (i / this.W) | 0;
    const c = i % this.W;
    this.pushLine(r);
    this.pushLine(this.H + c);
  }

  setCell(i, v) {
    this.grid[i] = v;
    this.trail[this.trailLen++] = i;
    this.unknown--;
    const r = (i / this.W) | 0;
    const c = i % this.W;
    this.ru[r]--;
    this.cu[c]--;
  }

  // Solve one line: 'ok' | 'bad' | 'budget'. Deductions go in the grid.
  solveLine(lid) {
    this.work++;
    if (this.work > this.budget) return 'budget';
    if (!this.free && --G.left < 0) return 'budget';
    const isRow = lid < this.H;
    const idx = isRow ? lid : lid - this.H;
    if (isRow ? this.ru[idx] === 0 : this.cu[idx] === 0) {
      // Fully known line: verify it directly against its own clue (O(n)
      // scan, no DP). The solve that set the last cell checked only its
      // own line's clue, so this line's clue was never verified against
      // the completed line; assuming consistency could return a grid
      // whose row (or column) violates its clue as 'solved'.
      const n = isRow ? this.W : this.H;
      const clue = isRow ? this.rc[idx] : this.cc[idx];
      let j = 0;
      let run = 0;
      for (let p = 0; p < n; p++) {
        const v = isRow ? this.grid[idx * this.W + p] : this.grid[p * this.W + idx];
        if (v === FILLED) {
          run++;
        } else if (run > 0) {
          if (j >= clue.length || clue[j] !== run) return 'bad';
          j++;
          run = 0;
        }
      }
      if (run > 0) {
        if (j >= clue.length || clue[j] !== run) return 'bad';
        j++;
      }
      if (j !== clue.length) return 'bad';
      this.lc = 0;
      return 'ok';
    }
    const n = isRow ? this.W : this.H;
    const clue = isRow ? this.rc[idx] : this.cc[idx];
    const k = clue.length;
    const line = this.line;
    const W = this.W;
    if (isRow) {
      const base = idx * W;
      for (let p = 0; p < n; p++) line[p] = this.grid[base + p];
    } else {
      for (let p = 0; p < n; p++) line[p] = this.grid[p * W + idx];
    }
    const fp = this.filledPref;
    const ep = this.emptyPref;
    fp[0] = 0;
    ep[0] = 0;
    for (let p = 0; p < n; p++) {
      fp[p + 1] = fp[p] + (line[p] === FILLED ? 1 : 0);
      ep[p + 1] = ep[p] + (line[p] === EMPTY ? 1 : 0);
    }

    const pref = this.pref;
    const suff = this.suff;
    const stride = n + 1;
    for (let i = 0; i <= n; i++) pref[i] = fp[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const bj = clue[j - 1];
      const rowJ = j * stride;
      const rowJm = (j - 1) * stride;
      pref[rowJ] = 0;
      for (let i = 1; i <= n; i++) {
        let v = 0;
        if (pref[rowJ + i - 1] && line[i - 1] !== FILLED) v = 1;
        if (!v) {
          const st = i - bj;
          if (st >= 0 && ep[i] - ep[st] === 0) {
            if (j === 1) {
              if (pref[st]) v = 1;
            } else if (st > 0 && line[st - 1] !== FILLED && pref[rowJm + st - 1]) {
              v = 1;
            }
          }
        }
        pref[rowJ + i] = v;
      }
    }
    if (!pref[k * stride + n]) return 'bad';
    const rowK = k * stride;
    for (let i = 0; i <= n; i++) suff[rowK + i] = fp[n] - fp[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const bj = clue[j];
      const rowJ = j * stride;
      const rowJp = (j + 1) * stride;
      suff[rowJ + n] = 0;
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (suff[rowJ + i + 1] && line[i] !== FILLED) v = 1;
        if (!v) {
          const e = i + bj;
          if (e <= n && ep[e] - ep[i] === 0) {
            if (j === k - 1) {
              if (suff[rowK + e]) v = 1;
            } else if (e < n && line[e] !== FILLED && suff[rowJp + e + 1]) {
              v = 1;
            }
          }
        }
        suff[rowJ + i] = v;
      }
    }
    const canF = this.canF;
    const canE = this.canE;
    canF.fill(0, 0, n);
    canE.fill(0, 0, n);
    for (let c = 0; c < n; c++) {
      if (line[c] !== UNKNOWN) continue;
      for (let j = 0; j <= k; j++) {
        if (pref[j * stride + c] && suff[j * stride + c + 1]) {
          canE[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const bj = clue[j];
      const rowJ = j * stride;
      const rowJp = (j + 1) * stride;
      for (let st = 0; st + bj <= n; st++) {
        let before;
        if (j === 0) before = pref[st] === 1;
        else before = st > 0 && line[st - 1] !== FILLED && pref[rowJ + st - 1] === 1;
        if (!before) continue;
        if (ep[st + bj] - ep[st] !== 0) continue;
        const e = st + bj;
        let after;
        if (j === k - 1) after = suff[rowK + e] === 1;
        else after = e < n && line[e] !== FILLED && suff[rowJp + e + 1] === 1;
        if (!after) continue;
        for (let c = st; c < e; c++) canF[c] = 1;
      }
    }
    let nChanged = 0;
    for (let c = 0; c < n; c++) {
      if (line[c] !== UNKNOWN) continue;
      const f = canF[c];
      const e = canE[c];
      if (!f && !e) return 'bad';
      if (f === e) continue;
      const v = f ? FILLED : EMPTY;
      if (isRow) this.setCell(idx * W + c, v);
      else this.setCell(c * W + idx, v);
      this.changed[nChanged++] = c;
    }
    this.lc = nChanged;
    return 'ok';
  }

  propagate() {
    while (this.qHead < this.queue.length) {
      const lid = this.queue[this.qHead++];
      this.inQ[lid] = 0;
      const r = this.solveLine(lid);
      if (r !== 'ok') return r;
      if (this.lc === 0) continue;
      const isRow = lid < this.H;
      for (let t = 0; t < this.lc; t++) {
        const c = this.changed[t];
        if (isRow) this.pushLine(this.H + c);
        else this.pushLine(c);
      }
    }
    return 'ok';
  }

  snap() {
    return {
      trailLen: this.trailLen,
      unknown: this.unknown,
      ru: this.ru.slice(),
      cu: this.cu.slice(),
    };
  }

  rest(s) {
    while (this.trailLen > s.trailLen) {
      this.grid[this.trail[--this.trailLen]] = UNKNOWN;
    }
    this.unknown = s.unknown;
    this.ru.set(s.ru);
    this.cu.set(s.cu);
    this.qHead = 0;
    this.queue.length = 0;
    this.inQ.fill(0);
  }

  setProp(i, v) {
    this.setCell(i, v);
    this.seedCell(i);
    return this.propagate();
  }

  // One bounded probe round: both values for up to maxCells unknown cells.
  probe(maxCells) {
    const total = this.H + this.W;
    const order = this.lo;
    for (let l = 0; l < total; l++) order[l] = l;
    for (let a = 1; a < total; a++) {
      const lid = order[a];
      const u = lid < this.H ? this.ru[lid] : this.cu[lid - this.H];
      let b = a - 1;
      while (b >= 0) {
        const lb = order[b];
        const ub = lb < this.H ? this.ru[lb] : this.cu[lb - this.H];
        if (ub <= u) break;
        order[b + 1] = lb;
        b--;
      }
      order[b + 1] = lid;
    }
    this.stamp++;
    const stamp = this.stamp;
    let tried = 0;
    let deduced = false;
    for (let oi = 0; oi < total && tried < maxCells; oi++) {
      const lid = order[oi];
      const isRow = lid < this.H;
      const idx = isRow ? lid : lid - this.H;
      const n = isRow ? this.W : this.H;
      for (let c = 0; c < n && tried < maxCells; c++) {
        const i = isRow ? idx * this.W + c : c * this.W + idx;
        if (this.grid[i] !== UNKNOWN) continue;
        if (this.ts[i] === stamp) continue;
        this.ts[i] = stamp;
        tried++;
        const snap = this.snap();
        let r = this.setProp(i, FILLED);
        if (r === 'bad') {
          this.rest(snap);
          r = this.setProp(i, EMPTY);
          if (r === 'bad') return { status: 'bad', deduced };
          if (r === 'budget') return { status: 'budget', deduced };
          deduced = true;
          if (this.unknown === 0) return { status: 'solved', deduced };
          continue;
        }
        if (r === 'budget') {
          this.rest(snap);
          return { status: 'budget', deduced };
        }
        if (this.unknown === 0) return { status: 'solved', deduced };
        this.rest(snap);
        r = this.setProp(i, EMPTY);
        if (r === 'bad') {
          this.rest(snap);
          r = this.setProp(i, FILLED);
          if (r === 'bad') return { status: 'bad', deduced };
          if (r === 'budget') return { status: 'budget', deduced };
          deduced = true;
          if (this.unknown === 0) return { status: 'solved', deduced };
          continue;
        }
        if (r === 'budget') {
          this.rest(snap);
          return { status: 'budget', deduced };
        }
        if (this.unknown === 0) return { status: 'solved', deduced };
        this.rest(snap);
      }
    }
    return { status: 'ok', deduced };
  }

  pick() {
    let best = -1;
    let bestCount = 1e9;
    let bestIsRow = true;
    for (let r = 0; r < this.H; r++) {
      const u = this.ru[r];
      if (u > 0 && u < bestCount) {
        bestCount = u;
        best = r;
        bestIsRow = true;
      }
    }
    for (let c = 0; c < this.W; c++) {
      const u = this.cu[c];
      if (u > 0 && u < bestCount) {
        bestCount = u;
        best = c;
        bestIsRow = false;
      }
    }
    if (best < 0) return -1;
    if (bestIsRow) {
      const base = best * this.W;
      for (let c = 0; c < this.W; c++) {
        if (this.grid[base + c] === UNKNOWN) return base + c;
      }
    } else {
      for (let r = 0; r < this.H; r++) {
        if (this.grid[r * this.W + best] === UNKNOWN) return r * this.W + best;
      }
    }
    return -1;
  }

  dfs(depth) {
    if (this.unknown === 0) return 'solved';
    if (this.work > this.budget) return 'budget';
    const i = this.pick();
    if (i < 0) return 'solved';
    for (const v of [FILLED, EMPTY]) {
      const snap = this.snap();
      const r = this.setProp(i, v);
      if (r === 'bad') {
        this.rest(snap);
        continue;
      }
      if (r === 'budget') {
        this.rest(snap);
        return 'budget';
      }
      if (this.unknown === 0) return 'solved';
      const r2 = this.dfs(depth + 1);
      if (r2 === 'solved') return 'solved';
      if (r2 === 'budget') {
        this.rest(snap);
        return 'budget';
      }
      this.rest(snap);
    }
    return 'fail';
  }

  solve() {
    this.seedAll();
    let r = this.propagate();
    if (r === 'bad') return 'bad';
    if (this.unknown === 0) return 'solved';
    if (r === 'budget') return 'budget';
    // Root-only probing: the inference that cracks mids; too dear per DFS node.
    // Free phase gets 2 rounds and no DFS.
    const rounds = this.free ? 2 : 8;
    for (let round = 0; round < rounds; round++) {
      const pr = this.probe(2000);
      if (pr.status === 'solved') return 'solved';
      if (pr.status === 'bad') return 'bad';
      if (pr.status === 'budget') return 'budget';
      if (!pr.deduced) break;
      if (this.unknown === 0) return 'solved';
    }
    if (this.free) return 'budget';
    r = this.dfs(0);
    if (r === 'solved') return 'solved';
    return r === 'fail' ? 'fail' : 'budget';
  }

  text() {
    const out = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      const base = r * this.W;
      for (let c = 0; c < this.W; c++) {
        s += this.grid[base + c] === FILLED ? '#' : '.';
      }
      out.push(s);
    }
    return out.join('\n') + '\n';
  }
}

function main() {
  const ids = readdirSync(I).sort();
  const puzzles = [];
  for (const id of ids) {
    const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    puzzles.push({ id, p });
  }
  for (let pi = 0; pi < puzzles.length; pi++) {
    const { id, p } = puzzles[pi];
    const free = G.left <= 0;
    const budget = free ? 3000 : capFor(p.W, p.H);
    const solver = new Puzzle(p, budget, free);
    solver.solve();
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), solver.text());
  }
}

main();

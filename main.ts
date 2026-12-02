// Nonogram solver — line solving (exact DP per line) + probing + depth-first
// search. Deterministic: no clock, no randomness; all work is counted in
// line solves and every budget is a work count, so two runs write identical
// bytes. Solves each puzzle of a set within a fixed per-puzzle work budget
// and always writes a well-formed grid (unknown cells as '.').
//
// Strategy per puzzle:
//   1. propagate: exact line solving to a fixed point (dirty-line queue).
//   2. probe at the root and at shallow search nodes: try every unknown cell
//      both ways with propagation; a contradiction rules a value out, and
//      cells both trials agree on are set.
//   3. DFS branching over whole-line patterns when some line has few valid
//      completions (counted exactly, ordered most-likely-first by the cells'
//      fill marginals), falling back to branching on the first unknown cell
//      of the line (row or column) with the fewest unknown cells, FILLED
//      first, when every line has too many completions to enumerate.
// A puzzle that exhausts its budget is answered with its partial grid.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- parsing
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  return { W, H, rows, cols };
}

function gridText(puz, grid) {
  const out = [];
  for (let y = 0; y < puz.H; y++) {
    let row = '';
    for (let x = 0; x < puz.W; x++) row += grid[y * puz.W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ------------------------------------------------------------ line solver
// Scratch buffers per line, reused across calls: fwd/bwd feasibility tables
// plus prefix counts and the fill-mark difference array.
function makeScratch(L, k) {
  return {
    fwd: new Uint8Array((k + 1) * (L + 1)),
    bwd: new Uint8Array((k + 1) * (L + 1)),
    preE: new Int32Array(L + 1),
    preF: new Int32Array(L + 1),
    mark: new Int32Array(L + 1),
    canEmpty: new Uint8Array(L),
    fwdC: new Float64Array((k + 1) * (L + 1)),
    bwdC: new Float64Array((k + 1) * (L + 1)),
    marg: new Float64Array(L),
  };
}

// Count valid completions of a line (capped at COUNT_CAP) and fill sc.marg
// with the per-cell fill marginal (fraction of completions filling the
// cell). Returns the capped count; 0 means contradiction. Pure counting DP
// over the same feasibility structure as solveLine; capping preserves
// positivity, so feasibility answers stay exact.
const COUNT_CAP = 100000;
function countLine(line, clue, sc) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const { fwdC, bwdC, preE, preF, marg } = sc;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;
  const cap = (v) => (v > COUNT_CAP ? COUNT_CAP : v);
  for (let i = 0; i <= L; i++) fwdC[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += fwdC[row + i - 1];
      const st = i - len;
      if (st >= 0 && noEmpty(st, i)) {
        if (j === 1) v += fwdC[st];
        else if (st >= 1 && line[st - 1] !== FILLED) v += fwdC[prev + st - 1];
      }
      fwdC[row + i] = cap(v);
    }
  }
  const total = fwdC[k * W1 + L];
  if (total === 0) return 0;
  for (let i = 0; i <= L; i++) bwdC[k * W1 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W1;
    const next = (j + 1) * W1;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      if (line[i] !== FILLED) v += bwdC[row + i + 1];
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        if (j === k - 1) v += bwdC[k * W1 + e];
        else if (e < L && line[e] !== FILLED) v += bwdC[next + e + 1];
      }
      bwdC[row + i] = cap(v);
    }
  }
  for (let c = 0; c < L; c++) marg[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W1;
    const next = (j + 1) * W1;
    for (let st = 0; st + len <= L; st++) {
      if (!noEmpty(st, st + len)) continue;
      let left;
      if (j === 0) left = fwdC[st];
      else left = st >= 1 && line[st - 1] !== FILLED ? fwdC[prev + st - 1] : 0;
      if (!left) continue;
      const e = st + len;
      let right;
      if (j === k - 1) right = bwdC[k * W1 + e];
      else right = e < L && line[e] !== FILLED ? bwdC[next + e + 1] : 0;
      if (!right) continue;
      const w = left * right / total;
      for (let c = st; c < e; c++) marg[c] += w;
    }
  }
  return total;
}

// Enumerate up to `cap` valid completions of a line (full-length arrays of
// FILLED/EMPTY), guided by the count tables countLine just built (>0 means
// a completion exists through that state). Call only after countLine on
// the same line/clue/scratch with a non-zero count.
function enumPatterns(line, clue, sc, cap) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const { fwdC, bwdC, preE } = sc;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const out = [];
  const pat = new Int8Array(L);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = pos; i < L; i++) {
        if (line[i] === FILLED) return;
        pat[i] = EMPTY;
      }
      out.push(pat.slice());
      return;
    }
    const len = clue[j];
    if (pos < L && line[pos] !== FILLED && bwdC[j * W1 + pos + 1] > 0 && fwdC[j * W1 + pos] > 0) {
      pat[pos] = EMPTY;
      rec(j, pos + 1);
      if (out.length >= cap) return;
    }
    const e = pos + len;
    if (e <= L && noEmpty(pos, e)) {
      let left;
      if (j === 0) left = fwdC[pos] > 0;
      else left = pos >= 1 && line[pos - 1] !== FILLED && fwdC[j * W1 + pos - 1] > 0;
      let right;
      if (j === k - 1) right = bwdC[k * W1 + e] > 0;
      else right = e < L && line[e] !== FILLED && bwdC[(j + 1) * W1 + e + 1] > 0;
      if (left && right) {
        for (let c = pos; c < e; c++) pat[c] = FILLED;
        if (j === k - 1) {
          for (let i = e; i < L; i++) {
            if (line[i] === FILLED) return;
            pat[i] = EMPTY;
          }
          out.push(pat.slice());
        } else {
          pat[e] = EMPTY;
          rec(j + 1, e + 1);
        }
      }
    }
  };
  rec(0, 0);
  return out;
}

// Exact line solve: writes the cells every placement agrees on into `out`
// (UNKNOWN where placements disagree). Returns false on contradiction.
// line/out are length-L Int8Arrays; clue is the block-length array.
function solveLine(line, clue, out, sc) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const { fwd, bwd, preE, preF, mark, canEmpty } = sc;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;

  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[row + i - 1]) ok = 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
        }
      }
      fwd[row + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;

  for (let i = 0; i <= L; i++) bwd[k * W1 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W1;
    const next = (j + 1) * W1;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[row + i + 1]) ok = 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W1 + e] ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
        }
      }
      bwd[row + i] = ok;
    }
  }

  for (let c = 0; c < L; c++) canEmpty[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W1 + c + 1]) { canEmpty[c] = 1; break; }
    }
  }
  for (let i = 0; i <= L; i++) mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W1;
    const next = (j + 1) * W1;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W1 + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------- solver
// Per-puzzle workspace: scratch per row/column line, reusable row/col
// buffers, dirty stacks, and the work counter.
function makeWorkspace(puz) {
  const rowSc = puz.rows.map((c) => makeScratch(puz.W, c.length));
  const colSc = puz.cols.map((c) => makeScratch(puz.H, c.length));
  return {
    puz,
    rowSc,
    colSc,
    rowBuf: new Int8Array(puz.W),
    rowOut: new Int8Array(puz.W),
    colBuf: new Int8Array(puz.H),
    colOut: new Int8Array(puz.H),
    rowDirty: new Uint8Array(puz.H),
    colDirty: new Uint8Array(puz.W),
    rowStack: new Int32Array(puz.H),
    colStack: new Int32Array(puz.W),
    work: 0, // line solves spent
  };
}

// Propagate to a fixed point. row0/col0 (or -1) seed the dirty sets; pass
// -1/-1 to dirty every line. Returns 'solved' | 'stuck' | 'contradiction'
// | 'out' (work budget exhausted). Mutates grid.
function propagate(ws, grid, budget, row0, col0) {
  const { puz, rowSc, colSc, rowBuf, rowOut, colBuf, colOut } = ws;
  const { W, H } = puz;
  const rowDirty = ws.rowDirty;
  const colDirty = ws.colDirty;
  rowDirty.fill(0);
  colDirty.fill(0);
  // -1 on a side seeds every line of that side; a non-negative value seeds
  // just that line. So (row, col) seeds one row + one column (a single-cell
  // trial), (row, -1) one row + every column (a whole-row branch), and
  // (-1, -1) the whole grid.
  let rs = 0;
  let cs = 0;
  if (row0 === -1) {
    for (let y = 0; y < H; y++) { rowDirty[y] = 1; ws.rowStack[rs++] = y; }
  } else {
    rowDirty[row0] = 1; ws.rowStack[rs++] = row0;
  }
  if (col0 === -1) {
    for (let x = 0; x < W; x++) { colDirty[x] = 1; ws.colStack[cs++] = x; }
  } else {
    colDirty[col0] = 1; ws.colStack[cs++] = col0;
  }
  while (rs > 0 || cs > 0) {
    while (rs > 0) {
      const y = ws.rowStack[--rs];
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ws.work > budget) return 'out';
      if (!solveLine(rowBuf, puz.rows[y], rowOut, rowSc[y])) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          if (!colDirty[x]) { colDirty[x] = 1; ws.colStack[cs++] = x; }
        }
      }
    }
    while (cs > 0) {
      const x = ws.colStack[--cs];
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ws.work > budget) return 'out';
      if (!solveLine(colBuf, puz.cols[x], colOut, colSc[x])) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          if (!rowDirty[y]) { rowDirty[y] = 1; ws.rowStack[rs++] = y; }
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

function verify(puz, grid) {
  const { W, H } = puz;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid, y * W, W), puz.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClueArr(col), puz.cols[x])) return false;
  }
  return true;
}

function lineClue(grid, off, len) {
  const out = [];
  let run = 0;
  for (let i = 0; i < len; i++) {
    if (grid[off + i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function lineClueArr(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

// Trial: copy grid, set one cell, propagate from that cell's lines only.
function trial(ws, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { W } = ws.puz;
  const st = propagate(ws, g, budget, (cell / W) | 0, cell % W);
  return { grid: g, status: st };
}

// Probing on a stuck grid (mutated in place): every unknown cell tried both
// ways; contradictions rule values out, agreements are set. Passes until a
// full pass moves nothing. Returns 'solved' | 'stuck' | 'contradiction' |
// 'out'.
function probe(ws, grid, budget) {
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (ws.work > budget) return 'out';
      const a = trial(ws, grid, cell, FILLED, budget);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      if (a.status === 'out') return 'out';
      const b = trial(ws, grid, cell, EMPTY, budget);
      if (b.status === 'solved') { grid.set(b.grid); return 'solved'; }
      if (b.status === 'out') return 'out';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const st = propagate(ws, grid, budget, -1, -1);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction' || st === 'out') return st;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// Branch cell: first unknown cell of the line (row or column) with the
// fewest unknown cells. Deterministic.
function branchCell(puz, grid) {
  const { W, H } = puz;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

// Pick a branching line: among the lines with the fewest unknown cells,
// count completions and take the smallest count. Returns null when no line
// has few enough completions to enumerate, 'contradiction' when some
// counted line has none, else {isRow, idx, patterns} with patterns ordered
// most-likely-first by fill marginals (the planted pattern is a typical
// one, so likely patterns are tried first).
const PATTERN_CAP = 512;
const PATTERN_CANDIDATES = 8;
function patternBranch(ws, grid) {
  const { puz, rowSc, colSc, rowBuf, colBuf } = ws;
  const { W, H } = puz;
  const cands = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) cands.push({ isRow: true, idx: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) cands.push({ isRow: false, idx: x, n });
  }
  cands.sort((a, b) => a.n - b.n || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
  let best = null;
  let bestCount = Infinity;
  for (const c of cands.slice(0, PATTERN_CANDIDATES)) {
    let line, clue, sc;
    if (c.isRow) {
      for (let x = 0; x < W; x++) rowBuf[x] = grid[c.idx * W + x];
      line = rowBuf; clue = puz.rows[c.idx]; sc = rowSc[c.idx];
    } else {
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + c.idx];
      line = colBuf; clue = puz.cols[c.idx]; sc = colSc[c.idx];
    }
    const cnt = countLine(line, clue, sc);
    if (cnt === 0) return 'contradiction';
    if (cnt < bestCount) {
      bestCount = cnt;
      best = { isRow: c.isRow, idx: c.idx, sc, line: line.slice() };
      if (cnt === 2) break;
    }
  }
  if (!best || bestCount > PATTERN_CAP) return null;
  const clue = best.isRow ? puz.rows[best.idx] : puz.cols[best.idx];
  const pats = enumPatterns(best.line, clue, best.sc, PATTERN_CAP);
  if (pats.length === 0) return 'contradiction';
  const marg = best.sc.marg;
  const scored = pats.map((pat) => {
    let s = 0;
    for (let i = 0; i < pat.length; i++) {
      if (best.line[i] !== UNKNOWN) continue;
      const m = Math.min(0.999999999, Math.max(0.000000001, marg[i]));
      s += pat[i] === FILLED ? Math.log(m) : Math.log(1 - m);
    }
    return { pat, s };
  });
  scored.sort((a, b) => b.s - a.s);
  return { isRow: best.isRow, idx: best.idx, patterns: scored.map((e) => e.pat) };
}

// Depth-first search. Probing at nodes of depth <= PROBE_DEPTH (root = 0).
// Returns a solved grid, or null when the budget runs out / no solution.
const PROBE_DEPTH = 2;
function dfs(ws, grid, budget, depth, row0, col0) {
  const st = propagate(ws, grid, budget, row0, col0);
  if (st === 'solved') return grid;
  if (st !== 'stuck') return null;
  if (depth <= PROBE_DEPTH) {
    const ps = probe(ws, grid, budget);
    if (ps === 'solved') return grid;
    if (ps !== 'stuck') return null;
  }
  const pb = patternBranch(ws, grid);
  if (pb === 'contradiction') return null;
  if (pb) {
    const { W, H } = ws.puz;
    for (const pat of pb.patterns) {
      const g = grid.slice();
      if (pb.isRow) {
        for (let x = 0; x < W; x++) g[pb.idx * W + x] = pat[x];
      } else {
        for (let y = 0; y < H; y++) g[y * W + pb.idx] = pat[y];
      }
      const r = dfs(ws, g, budget, depth + 1, pb.isRow ? pb.idx : -1, pb.isRow ? -1 : pb.idx);
      if (r) return r;
      if (ws.work > budget) return null;
    }
    return null;
  }
  const cell = branchCell(ws.puz, grid);
  if (cell < 0) return null;
  const { W } = ws.puz;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const r = dfs(ws, g, budget, depth + 1, (cell / W) | 0, cell % W);
    if (r) return r;
    if (ws.work > budget) return null;
  }
  return null;
}

// Per-puzzle work budget by size: small puzzles need little, medium ones
// get headroom over what the practice set needed (i005: 76k), big ones get
// a token shot (they do not solve by DFS in any affordable budget). A
// global cap bounds the whole set's work no matter how hard the draw is:
// worst case ~600k line solves, ~15-20 s on this machine, well inside the
// 60 s wall even on a slower grader.
const GLOBAL_WORK_CAP = 600000;
let globalWork = 0;
function budgetFor(puz) {
  const cells = puz.W * puz.H;
  let cap;
  if (cells <= 700) cap = 30000;
  else if (cells <= 1300) cap = 150000;
  else if (cells <= 2200) cap = 400000;
  else cap = 75000;
  return Math.min(cap, Math.max(5000, GLOBAL_WORK_CAP - globalWork));
}

function solvePuzzle(puz) {
  const ws = makeWorkspace(puz);
  const budget = budgetFor(puz);
  const grid = new Int8Array(puz.W * puz.H);
  const solved = dfs(ws, grid, budget, 0, -1, -1);
  globalWork += ws.work;
  return { grid: solved ?? grid, solved: solved !== null, work: ws.work, budget };
}

// ------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puz = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(puz);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puz, grid));
}

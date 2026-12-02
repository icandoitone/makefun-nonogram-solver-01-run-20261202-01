// main.ts — deterministic nonogram solver for make.fun nonogram-solver-01.
//
// One program answers a set of 10 nonogram puzzles in a single run.
// Input:  /input/<id>/puzzle.txt   ("<width> <height>", then one clue line
//          per row top to bottom, then one per column left to right;
//          clue lengths separated by single spaces, an empty clue is "0").
// Output: /output/<id>/solution.txt (one line per row, '#' filled, '.' empty).
//
// Method: exact line solving by dynamic programming (enumerate the placements
// consistent with a line's clue and its known cells, intersect them to fix
// forced cells), iterated to a fixed point; probing (try an undecided cell
// both ways, keep deductions common to both branches) when propagation
// stalls; and backtracking search that branches on a whole line's placements
// (or a single cell when a line has too many placements), with propagation
// at every node. Every tie is broken by a fixed order, there is no
// randomness, and every budget is counted in work units (line solves and
// search nodes), never in wall-clock time — so two runs on the same set
// write byte-identical output.
//
// Written fresh for this competition from the kit's competition.yaml and
// RULES.txt. Plain JavaScript (no type syntax), so Node 22 runs it as-is.
import * as fs from "node:fs";
import * as path from "node:path";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = "/input";
const OUTPUT_DIR = "/output";

// Deterministic work budgets (counted in work units, never in time).
// The scored set mixes sizes, and the large puzzles (over 50 a side) are
// nearly immune to propagation and probing, so they get a small budget:
// spending the wall on them would only risk the whole run timing out.
// The smaller puzzles, where propagation and probing actually move, get
// the generous budget.
const NODE_CAP_SMALL = 50000; // search nodes per puzzle, side <= 50
const NODE_CAP_LARGE = 1500; // search nodes per puzzle, side > 50
const SOLVE_CAP_GLOBAL = 600000; // real line solves across the whole set
const PROBE_ROUNDS_SMALL = 12; // full probing rounds, side <= 50
const PROBE_ROUNDS_LARGE = 3; // full probing rounds, side > 50
const PROBE_CAP_SMALL = 60000; // probe propagations per puzzle, side <= 50
const PROBE_CAP_LARGE = 12000; // probe propagations per puzzle, side > 50
const PLACEMENT_BRANCH_MAX = 32; // branch on whole-line placements when count <= this
const ENUM_LIMIT = 64; // placements enumerated at most (for branching / freq)

// ---------------------------------------------------------------------------
// Line solving: DP over placements of one line.
// ---------------------------------------------------------------------------

// Scratch buffers reused across line solves of one puzzle, so solving a line
// allocates nothing. Sized for the puzzle's longest line / longest clue.
function makeScratch(maxLen, maxBlocks) {
  const stride = maxBlocks + 1;
  return {
    stride,
    F: new Uint8Array((maxLen + 1) * stride),
    G: new Uint8Array((maxLen + 1) * stride),
    C: new Float64Array((maxLen + 1) * stride),
    forced: new Int8Array(maxLen),
    diff: new Int32Array(maxLen + 1),
    badFill: new Int32Array(maxLen + 1),
  };
}

// Solve one line. clue: number[] of block lengths ("0" means no blocks).
// cells: Uint8Array of UNKNOWN / FILLED / EMPTY, length n.
// Returns { ok, forced, count }: forced[i] is FILLED / EMPTY when every
// placement consistent with the clue and the known cells agrees on cell i,
// else UNKNOWN; count is the number of consistent placements, capped at
// countCap + 1 (so countCap + 1 means "more than countCap").
// When ok is false the line has no consistent placement.
function solveLine(clue, cells, countCap, sc) {
  const n = cells.length;
  const blocks = clue.length === 1 && clue[0] === 0 ? [] : clue;
  const m = blocks.length;
  const S = sc.stride;
  const F = sc.F;
  const G = sc.G;
  const C = sc.C;
  const badFill = sc.badFill;

  for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === EMPTY ? 1 : 0);
  const rangeFillable = (s, e) => badFill[e] - badFill[s] === 0;

  // F[i][j]: the first j blocks fit inside cells[0..i).
  F[0] = 1;
  for (let j = 1; j <= m; j++) F[j] = 0;
  for (let i = 1; i <= n; i++) {
    const base = i * S;
    F[base] = F[base - S] && cells[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= m; j++) {
      let v = 0;
      if (cells[i - 1] !== FILLED && F[base - S + j]) {
        v = 1;
      } else {
        const s = i - blocks[j - 1];
        if (s >= 0 && rangeFillable(s, i)) {
          if (s === 0) {
            if (j === 1) v = 1;
          } else if (cells[s - 1] !== FILLED && F[(s - 1) * S + j - 1]) {
            v = 1;
          }
        }
      }
      F[base + j] = v;
    }
  }

  // G[i][j]: blocks j..m-1 fit inside cells[i..n).
  const nBase = n * S;
  G[nBase + m] = 1;
  for (let j = 0; j < m; j++) G[nBase + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    G[base + m] = G[base + S + m] && cells[i] !== FILLED ? 1 : 0;
    for (let j = m - 1; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED && G[base + S + j]) {
        v = 1;
      } else {
        const e = i + blocks[j];
        if (e <= n && rangeFillable(i, e)) {
          if (e === n) {
            if (j === m - 1) v = 1;
          } else if (cells[e] !== FILLED && G[(e + 1) * S + j + 1]) {
            v = 1;
          }
        }
      }
      G[base + j] = v;
    }
  }

  if (!F[nBase + m]) return { ok: false };

  // Forced cells: a cell is forced filled when no placement leaves it empty,
  // forced empty when no placement fills it.
  const forced = sc.forced;
  const diff = sc.diff;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < m; j++) {
    const b = blocks[j];
    for (let s = 0; s + b <= n; s++) {
      const beforeOk = s === 0 ? j === 0 : cells[s - 1] !== FILLED && F[(s - 1) * S + j];
      if (!beforeOk) continue;
      if (!rangeFillable(s, s + b)) continue;
      const e = s + b;
      const afterOk = e === n ? j === m - 1 : cells[e] !== FILLED && G[(e + 1) * S + j + 1];
      if (!afterOk) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    const canBeFilled = run > 0;
    let canBeEmpty = false;
    if (cells[p] !== FILLED) {
      for (let j = 0; j <= m; j++) {
        if (F[p * S + j] && G[(p + 1) * S + j]) {
          canBeEmpty = true;
          break;
        }
      }
    }
    if (!canBeFilled && !canBeEmpty) return { ok: false };
    forced[p] =
      canBeFilled && !canBeEmpty ? FILLED : canBeEmpty && !canBeFilled ? EMPTY : UNKNOWN;
  }

  // Placement count, capped (cap + 1 means "more than cap").
  const cap = countCap + 1;
  C[0] = 1;
  for (let j = 1; j <= m; j++) C[j] = 0;
  for (let i = 1; i <= n; i++) {
    const base = i * S;
    C[base] = cells[i - 1] !== FILLED ? C[base - S] : 0;
    for (let j = 1; j <= m; j++) {
      let v = cells[i - 1] !== FILLED ? C[base - S + j] : 0;
      const s = i - blocks[j - 1];
      if (s >= 0 && rangeFillable(s, i)) {
        if (s === 0) {
          if (j === 1) v += 1;
        } else if (cells[s - 1] !== FILLED) {
          v += C[(s - 1) * S + j - 1];
        }
      }
      C[base + j] = v > cap ? cap : v;
    }
  }
  return { ok: true, forced, count: C[nBase + m] };
}

// Memoised line solving for one puzzle. The same line pattern is solved
// many times across probes and search nodes, and the result depends only
// on the clue and the pattern, so cache it. The cache is purely a memo:
// it never changes what the solver returns, only how fast it gets there.
// budget.solves counts cache misses (real line solves), which is what the
// wall budget is spent on.
const LINE_CACHE_LIMIT = 100000;

function solveLineCached(isRow, idx, clue, cells, sc, cache, budget) {
  const n = cells.length;
  const parts = new Array(n);
  for (let i = 0; i < n; i++) parts[i] = cells[i];
  const key = (isRow ? "r" : "c") + idx + ":" + parts.join("");
  const hit = cache.get(key);
  if (hit) return hit;
  if (++budget.solves > budget.solveCap) {
    budget.aborted = true;
    return null;
  }
  const res = solveLine(clue, cells, 4096, sc);
  if (!res.ok) {
    const entry = { ok: false };
    if (cache.size < LINE_CACHE_LIMIT) cache.set(key, entry);
    return entry;
  }
  const entry = { ok: true, forced: res.forced.slice(0, n), count: res.count };
  if (cache.size < LINE_CACHE_LIMIT) cache.set(key, entry);
  return entry;
}

// Enumerate the consistent placements of one line, in order of increasing
// block start positions, stopping after `limit` placements. Each placement
// is a Uint8Array of FILLED / EMPTY over the whole line. Returns the list
// (possibly truncated) and whether the enumeration ran to completion.
function enumeratePlacements(clue, cells, limit) {
  const n = cells.length;
  const blocks = clue.length === 1 && clue[0] === 0 ? [] : clue;
  const m = blocks.length;
  const out = [];
  const cur = new Uint8Array(n).fill(EMPTY);

  // Suffix room: blocks t..m-1 need sum(blocks[t..]) + (m - 1 - t) cells.
  const suffix = new Int32Array(m + 1);
  for (let t = m - 1; t >= 0; t--) suffix[t] = suffix[t + 1] + blocks[t] + 1;

  function rec(j, pos) {
    if (out.length >= limit) return;
    if (j === m) {
      for (let i = pos; i < n; i++) if (cells[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const b = blocks[j];
    const maxStart = n - suffix[j] + 1;
    for (let s = pos; s <= maxStart; s++) {
      if (out.length >= limit) return;
      // Gap cells [pos, s) must all be empty-able; a known-filled cell there
      // rules out this and every later start, so stop the loop.
      let gapOk = true;
      for (let p = pos; p < s; p++) {
        if (cells[p] === FILLED) {
          gapOk = false;
          break;
        }
      }
      if (!gapOk) return;
      // The cell just before the block must be empty-able.
      if (s > 0 && cells[s - 1] === FILLED) continue;
      // The block's cells must all be fillable.
      let fillOk = true;
      for (let p = s; p < s + b; p++) {
        if (cells[p] === EMPTY) {
          fillOk = false;
          break;
        }
      }
      if (!fillOk) continue;
      for (let p = s; p < s + b; p++) cur[p] = FILLED;
      rec(j + 1, s + b + 1);
      for (let p = s; p < s + b; p++) cur[p] = EMPTY;
    }
  }
  rec(0, 0);
  return { list: out, complete: out.length < limit };
}

// Order placements by likelihood under the per-cell fill frequencies across
// the enumerated placements (most likely first). Stable: ties keep the
// enumeration order, so the result is fully deterministic.
function orderPlacements(placements, len) {
  const freq = new Float64Array(len);
  for (const pl of placements) {
    for (let p = 0; p < len; p++) if (pl[p] === FILLED) freq[p]++;
  }
  const n = placements.length;
  const scored = placements.map((pl) => {
    let s = 0;
    for (let p = 0; p < len; p++) {
      const f = freq[p] / n;
      s += pl[p] === FILLED ? Math.log(f + 1e-9) : Math.log(1 - f + 1e-9);
    }
    return { pl, s };
  });
  scored.sort((a, b) => b.s - a.s);
  return scored.map((x) => x.pl);
}

// ---------------------------------------------------------------------------
// Grid helpers.
// ---------------------------------------------------------------------------

function cloneGrid(grid) {
  return grid.map((row) => row.slice());
}

function gridSolved(grid) {
  for (let r = 0; r < grid.length; r++) {
    const row = grid[r];
    for (let c = 0; c < row.length; c++) if (row[c] === UNKNOWN) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let r = 0; r < grid.length; r++) {
    const row = grid[r];
    for (let c = 0; c < row.length; c++) if (row[c] === UNKNOWN) n++;
  }
  return n;
}

// ---------------------------------------------------------------------------
// Propagation: solve lines until no line changes anything.
// budget: shared work budget { solves, solveCap, nodes, nodeCap, probes,
//           probeCap, aborted }. Returns { ok, aborted }.
// ---------------------------------------------------------------------------

function propagate(grid, W, H, rowClues, colClues, sc, budget, cache, changed) {
  // changed: the [r, c] cells that differ from the last fixed point the
  // caller propagated (null = the whole grid is unpropagated). Only the
  // rows and columns of those cells can have changed their line pattern,
  // so only they need solving first; the queue then follows every cascade.
  // Starting from a fixed point this reaches the same fixed point as a
  // full pass, for far fewer line solves.
  const q = [];
  const inQ = new Uint8Array(H + W);
  const enqueue = (id) => {
    if (!inQ[id]) {
      q.push(id);
      inQ[id] = 1;
    }
  };
  if (!changed) {
    for (let i = 0; i < H + W; i++) enqueue(i);
  } else {
    for (const [r, c] of changed) {
      enqueue(r);
      enqueue(H + c);
    }
  }
  const line = new Uint8Array(Math.max(W, H));
  let head = 0;
  while (head < q.length) {
    const id = q[head++];
    inQ[id] = 0;
    let isRow;
    let idx;
    let len;
    let clue;
    if (id < H) {
      isRow = true;
      idx = id;
      len = W;
      clue = rowClues[idx];
      for (let c = 0; c < W; c++) line[c] = grid[idx][c];
    } else {
      isRow = false;
      idx = id - H;
      len = H;
      clue = colClues[idx];
      for (let r = 0; r < H; r++) line[r] = grid[r][idx];
    }
    const res = solveLineCached(
      isRow,
      idx,
      clue,
      line.subarray(0, len),
      sc,
      cache,
      budget,
    );
    if (!res) return { ok: true, aborted: true };
    if (!res.ok) return { ok: false, aborted: false };
    const forced = res.forced;
    for (let p = 0; p < len; p++) {
      if (forced[p] === UNKNOWN) continue;
      if (isRow) {
        if (grid[idx][p] !== UNKNOWN) continue;
        grid[idx][p] = forced[p];
        enqueue(H + p);
      } else {
        if (grid[p][idx] !== UNKNOWN) continue;
        grid[p][idx] = forced[p];
        enqueue(p);
      }
    }
  }
  return { ok: true, aborted: false };
}

// ---------------------------------------------------------------------------
// Probing: pick the line with the fewest unknown cells, try each of its
// undecided cells both ways with propagation, and keep the deductions that
// hold in both branches (or follow from one branch contradicting).
// Returns the number of deductions applied, or -1 when the probe budget
// ran out (caller then stops probing and goes to search).
// ---------------------------------------------------------------------------

function fullProbe(grid, W, H, rowClues, colClues, sc, budget, cache) {
  // One full probing round: try every currently-unknown cell both ways,
  // each time propagating from that single changed cell. A value whose
  // branch contradicts forces the other value; a cell that both branches
  // agree on is forced to the agreed value. All deductions are entailed
  // by the grid as it stands, so they are all applied at the end of the
  // round and the grid is propagated again. Returns the number of
  // deductions applied, -1 when a work budget ran out, -2 on contradiction
  // (which cannot happen from a grid that has a solution).
  const deductions = new Map(); // "r,c" -> value
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) {
      if (grid[r][c] !== UNKNOWN) continue;
      if (deductions.has(r + "," + c)) continue;
      if (budget.probes >= budget.probeCap) return -1;
      let forcedVal = 0;
      const branches = [];
      for (const v of [FILLED, EMPTY]) {
        budget.probes++;
        const g2 = cloneGrid(grid);
        g2[r][c] = v;
        const pr = propagate(g2, W, H, rowClues, colClues, sc, budget, cache, [
          [r, c],
        ]);
        if (!pr.ok) {
          forcedVal = v === FILLED ? EMPTY : FILLED;
          break;
        }
        if (pr.aborted || budget.aborted) return -1;
        branches.push(g2);
      }
      if (forcedVal) {
        deductions.set(r + "," + c, forcedVal);
        continue;
      }
      if (branches.length === 2) {
        for (let rr = 0; rr < H; rr++) {
          for (let cc = 0; cc < W; cc++) {
            if (
              grid[rr][cc] === UNKNOWN &&
              branches[0][rr][cc] !== UNKNOWN &&
              branches[0][rr][cc] === branches[1][rr][cc]
            ) {
              deductions.set(rr + "," + cc, branches[0][rr][cc]);
            }
          }
        }
      }
    }
  }
  const changed = [];
  for (const [key, v] of deductions) {
    const [r, c] = key.split(",").map(Number);
    if (grid[r][c] === UNKNOWN) {
      grid[r][c] = v;
      changed.push([r, c]);
    }
  }
  if (changed.length > 0) {
    const pr = propagate(grid, W, H, rowClues, colClues, sc, budget, cache, changed);
    if (!pr.ok) return -2;
    if (pr.aborted || budget.aborted) return -1;
  }
  return deductions.size;
}

// ---------------------------------------------------------------------------
// Search: propagate, then branch on a line's placements (or one cell).
// Returns the solved grid, null when the puzzle has no solution from here,
// or the ABORTED marker when a work budget ran out.
// ---------------------------------------------------------------------------

const ABORTED = Symbol("aborted");

function dfs(grid, W, H, rowClues, colClues, sc, budget, cache, changed) {
  const pr = propagate(grid, W, H, rowClues, colClues, sc, budget, cache, changed);
  if (!pr.ok) return null;
  if (pr.aborted || budget.aborted) return ABORTED;
  if (gridSolved(grid)) return grid;
  if (++budget.nodes > budget.nodeCap) {
    budget.aborted = true;
    return ABORTED;
  }

  // Branch-line candidates: fewest unknowns, then largest clue sum,
  // rows before columns, lowest index. Take the first few and pick the
  // one with the smallest exact placement count.
  const cands = [];
  const lineBuf = new Uint8Array(Math.max(W, H));
  for (let r = 0; r < H; r++) {
    let unk = 0;
    let sum = 0;
    for (let c = 0; c < W; c++) if (grid[r][c] === UNKNOWN) unk++;
    for (const b of rowClues[r]) sum += b;
    if (unk > 0) cands.push({ isRow: true, idx: r, unk, sum });
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    let sum = 0;
    for (let r = 0; r < H; r++) if (grid[r][c] === UNKNOWN) unk++;
    for (const b of colClues[c]) sum += b;
    if (unk > 0) cands.push({ isRow: false, idx: c, unk, sum });
  }
  cands.sort(
    (a, b) =>
      a.unk - b.unk ||
      b.sum - a.sum ||
      (a.isRow === b.isRow ? 0 : a.isRow ? -1 : 1) ||
      a.idx - b.idx,
  );
  const shortlist = cands.slice(0, 6);
  let best = null;
  for (const cand of shortlist) {
    const len = cand.isRow ? W : H;
    const clue = cand.isRow ? rowClues[cand.idx] : colClues[cand.idx];
    if (cand.isRow) {
      for (let c = 0; c < W; c++) lineBuf[c] = grid[cand.idx][c];
    } else {
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r][cand.idx];
    }
    const res = solveLineCached(
      cand.isRow,
      cand.idx,
      clue,
      lineBuf.subarray(0, len),
      sc,
      cache,
      budget,
    );
    if (!res) return ABORTED;
    if (!res.ok) return null;
    const count = res.count;
    if (!best || count < best.count) {
      best = { ...cand, count, cells: lineBuf.slice(0, len), clue };
    }
    if (count <= 1) break;
  }
  if (!best) return null;

  if (best.count <= PLACEMENT_BRANCH_MAX) {
    // Branch over the line's placements, most likely first.
    const { list } = enumeratePlacements(best.clue, best.cells, best.count);
    const ordered = orderPlacements(list, best.cells.length);
    // The cells of this line that were undecided before the branch are
    // the ones that changed, so the child's propagation starts from them.
    const changedCells = [];
    for (let p = 0; p < best.cells.length; p++) {
      if (best.cells[p] === UNKNOWN) {
        changedCells.push(best.isRow ? [best.idx, p] : [p, best.idx]);
      }
    }
    for (const pl of ordered) {
      const g2 = cloneGrid(grid);
      if (best.isRow) {
        for (let c = 0; c < W; c++) g2[best.idx][c] = pl[c];
      } else {
        for (let r = 0; r < H; r++) g2[r][best.idx] = pl[r];
      }
      const out = dfs(g2, W, H, rowClues, colClues, sc, budget, cache, changedCells);
      if (out === ABORTED) return ABORTED;
      if (out) return out;
    }
    return null;
  }

  // Too many placements: branch on a single undecided cell of the line.
  // Pick the cell whose fill frequency across the line's sampled placements
  // is closest to a half (the most informative cell), and try first the
  // value the placements favour for that cell.
  const { list } = enumeratePlacements(best.clue, best.cells, ENUM_LIMIT);
  let pos = -1;
  let bestScore = Infinity;
  let posFreq = 0;
  if (list.length > 0) {
    for (let p = 0; p < best.cells.length; p++) {
      if (best.cells[p] !== UNKNOWN) continue;
      let votes = 0;
      for (const pl of list) if (pl[p] === FILLED) votes++;
      const f = votes / list.length;
      const score = Math.abs(f - 0.5);
      if (score < bestScore) {
        bestScore = score;
        pos = p;
        posFreq = f;
      }
    }
  }
  if (pos < 0) {
    for (let p = 0; p < best.cells.length; p++) {
      if (best.cells[p] === UNKNOWN) {
        pos = p;
        break;
      }
    }
  }
  const firstVal = posFreq >= 0.5 ? FILLED : EMPTY;
  const order = firstVal === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const g2 = cloneGrid(grid);
    if (best.isRow) g2[best.idx][pos] = v;
    else g2[pos][best.idx] = v;
    const changedCell = best.isRow ? [[best.idx, pos]] : [[pos, best.idx]];
    const out = dfs(g2, W, H, rowClues, colClues, sc, budget, cache, changedCell);
    if (out === ABORTED) return ABORTED;
    if (out) return out;
  }
  return null;
}

// ---------------------------------------------------------------------------
// One puzzle.
// ---------------------------------------------------------------------------

function solvePuzzle(rowClues, colClues, W, H, budget) {
  let maxBlocks = 1;
  for (const cl of rowClues) maxBlocks = Math.max(maxBlocks, cl.length);
  for (const cl of colClues) maxBlocks = Math.max(maxBlocks, cl.length);
  const sc = makeScratch(Math.max(W, H), maxBlocks);

  const grid = [];
  for (let r = 0; r < H; r++) grid.push(new Uint8Array(W));

  const cache = new Map();
  const large = Math.max(W, H) > 50;
  const localBudget = {
    solves: budget.solves,
    solveCap: budget.solveCap,
    nodes: 0,
    nodeCap: large ? NODE_CAP_LARGE : NODE_CAP_SMALL,
    probes: 0,
    probeCap: large ? PROBE_CAP_LARGE : PROBE_CAP_SMALL,
    aborted: false,
  };
  const probeRounds = large ? PROBE_ROUNDS_LARGE : PROBE_ROUNDS_SMALL;

  let pr = propagate(grid, W, H, rowClues, colClues, sc, localBudget, cache, null);
  if (!pr.ok) return grid; // no solution from here; best effort below
  if (pr.aborted) {
    budget.solves = localBudget.solves;
    return grid;
  }

  // Full probing rounds while propagation alone is stuck. Each round
  // either forces cells (and the next round starts from a tighter grid)
  // or finds nothing, in which case search takes over.
  for (let round = 0; round < probeRounds; round++) {
    if (gridSolved(grid)) break;
    const made = fullProbe(grid, W, H, rowClues, colClues, sc, localBudget, cache);
    if (made <= 0) break;
  }

  if (!gridSolved(grid) && !localBudget.aborted) {
    const solved = dfs(grid, W, H, rowClues, colClues, sc, localBudget, cache, null);
    budget.solves = localBudget.solves;
    if (solved && solved !== ABORTED) return solved;
    // Search failed or ran out of budget: fall through with the best
    // partial grid we have (unknowns are written as '.' by the caller).
    return grid;
  }
  budget.solves = localBudget.solves;
  return grid;
}

// ---------------------------------------------------------------------------
// Parsing and main.
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text
    .split("\n")
    .map((l) => l.trim())
    .filter((l) => l.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const rowClues = [];
  for (let r = 0; r < H; r++) {
    rowClues.push(lines[1 + r].split(/\s+/).map(Number));
  }
  const colClues = [];
  for (let c = 0; c < W; c++) {
    colClues.push(lines[1 + H + c].split(/\s+/).map(Number));
  }
  return { W, H, rowClues, colClues };
}

function main() {
  const ids = fs
    .readdirSync(INPUT_DIR, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort();
  const budget = { solves: 0, solveCap: SOLVE_CAP_GLOBAL };
  for (const id of ids) {
    const puzzlePath = path.join(INPUT_DIR, id, "puzzle.txt");
    if (!fs.existsSync(puzzlePath)) continue;
    const { W, H, rowClues, colClues } = parsePuzzle(
      fs.readFileSync(puzzlePath, "utf8"),
    );
    const grid = solvePuzzle(rowClues, colClues, W, H, budget);
    const outDir = path.join(OUTPUT_DIR, id);
    fs.mkdirSync(outDir, { recursive: true });
    const out = [];
    for (let r = 0; r < H; r++) {
      let line = "";
      for (let c = 0; c < W; c++) {
        line += grid[r][c] === FILLED ? "#" : ".";
      }
      out.push(line);
    }
    fs.writeFileSync(path.join(outDir, "solution.txt"), out.join("\n") + "\n", "utf8");
  }
}

main();

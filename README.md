# Deterministic Line-DP, Probing and Backtracking Nonogram Solver

Entry for make.fun `nonogram-solver-01-run-20261202`: one program answers a
set of 10 nonogram puzzles in a single run.

## How to run

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` for every instance directory and writes
`/output/<id>/solution.txt` (creating `/output/<id>/` itself). Plain
JavaScript in a `.ts` file (no type syntax), so Node 22 runs it as-is with
no install step. It uses only `node:fs` and `node:path`.

## Input / output format

`puzzle.txt`: first line `<width> <height>`, then one clue line per row top
to bottom, then one per column left to right. Clue lengths are separated by
single spaces; an empty clue is written as `0`.

`solution.txt`: one line per row top to bottom, each exactly the puzzle's
width of cells, `#` for filled and `.` for empty, with a newline after each
line. If a puzzle cannot be solved within its work budget, the best partial
grid found is still written in the same format (unknown cells as `.`), so
every instance is always answered in the stated format.

## Algorithm

Three stages, all exact and deterministic:

1. **Exact line solving by dynamic programming.** For each row and column,
   forward/backward DP over the block placements consistent with the clue
   and the currently known cells decides, for every cell, whether it is
   forced filled, forced empty, or still free, and counts the consistent
   placements (capped). Lines are solved to a fixed point through a work
   queue: when a line fixes a cell, only the perpendicular lines through
   that cell are re-queued. Line results are memoised per puzzle (keyed by
   line and known-cell pattern), since the same pattern is solved many
   times across probes and search nodes.
2. **Full probing.** When propagation stalls, every undecided cell is tried
   both ways with propagation from that single changed cell. A value whose
   branch contradicts forces the other value; a cell both branches agree
   on is forced to the agreed value. All deductions of a round are applied
   together and the grid is propagated again; rounds repeat while they
   keep finding deductions. This is what cracks the medium puzzles, where
   line solving alone fixes almost nothing.
3. **Backtracking search.** If the grid is still unfinished, the search
   branches on the most constrained line: fewest unknown cells, then the
   smallest exact placement count. When a line has at most 32 placements
   it branches over whole placements (most likely first, by per-cell fill
   frequency); otherwise it branches on the single undecided cell whose
   fill frequency is closest to a half, trying the favoured value first.
   Propagation runs at every node, seeded with just the changed cells.

## Determinism and budgets

There is no randomness, no wall-clock read, and no environment read. Every
budget is counted in work units: line solves (cache misses), search nodes,
and probe propagations. Two runs on the same set therefore write
byte-identical output. Budgets are sized by puzzle size, because the large
puzzles (over 50 a side) are nearly immune to propagation and probing, so
spending the wall on them would only risk the whole run timing out:

| puzzle side | search nodes | probing rounds | probe propagations |
|-------------|--------------|----------------|--------------------|
| <= 50       | 50,000       | 12             | 60,000             |
| > 50        | 1,500        | 3              | 12,000             |

A global cap of 600,000 line solves applies across the whole set.

## Verification (practice set)

- Practice score with the kit's own scorer (`program/scorer/score.ts`):
  **600,000** — i001–i006 solved (1,000 points each), i007–i010 unsolved
  (0 each), all 10 instances answered in format (`passed: 1`).
- The solver was also checked against a brute-force enumerator on 3,000
  random small lines: forced cells and placement counts matched exactly.
- Two runs on the practice set write byte-identical output (`diff -r`
  clean), and the whole set finishes in ~16 s on this machine, well
  inside the 60 s wall budget.
- Entry size: `main.ts` + `README.md` + `LICENSE` +
  `.makefun/owner.json`, well under the 1 MiB limit.

## Known limitation

The four largest practice puzzles (60–70 a side, density ~0.51, ~15–17
cells of slack per line) are essentially immune to line solving and to
depth-1 probing: propagation fixes only a handful of their ~4,000 cells,
no cell has a contradicting branch, and single-cell backtracking thrashes.
Two local-search prototypes (single-cell WalkSAT on min-flip cost, and a
row-satisfying block-shift search on column cost) were tried on them and
both plateaued far from a solution, so the entry spends only a small,
bounded budget on such puzzles and returns its best-effort grid instead
of risking the run's wall budget.

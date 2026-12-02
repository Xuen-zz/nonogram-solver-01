# Nonogram solver

A deterministic nonogram (paint-by-numbers) solver for make.fun's
`nonogram-solver-01` competition. One run answers all 10 instances of a set
within a fixed work budget — no clock, no randomness, so two runs write
byte-identical outputs.

## How it works

1. **Exact line solving** — each row/column is solved exactly by a
   forward/backward dynamic program over its block clues: cells every
   placement agrees on are forced, a line with no placement is a
   contradiction. Solved to a fixed point over a dirty-line queue, so only
   lines touched by a change are re-solved.
2. **Probing** — at the root and shallow search nodes, every unknown cell is
   tried both ways with propagation; a value that contradicts is ruled out,
   and cells both trials agree on are set.
3. **Depth-first search** — branches on the first unknown cell of the line
   (row or column) with the fewest unknown cells, FILLED first, with
   propagation after each guess.
4. **Work budgets, not time** — each puzzle gets a fixed budget counted in
   line solves (small puzzles 30k, medium up to 400k, large 75k), and the
   whole set is capped at 600k line solves, so the run stays well inside the
   60 s wall on any draw. A puzzle that exhausts its budget is answered with
   its partial grid (unknown cells as `.`), always in the stated format.

## Run

```
node main.ts            # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths (as the kit's
starter does). Plain JavaScript in a `.ts` file — Node 22 runs it as-is, no
dependencies, no install step.

## Practice-set results (kit)

- Score **600,000** / 1,000,000 — solves i001–i006, all 10 instances answered
  in format; house baseline line-guess 1.0.0 scores 200,000 (i001, i003).
- Whole-set wall time ≈ 10 s on this machine (limit 60 s).
- Two runs produce byte-identical outputs (verified with `diff -r`).

## Known limits

- The 60–70-side puzzles in this competition are random planted grids at
  ~50% density: line solving settles almost nothing (2 of 4,026 cells on
  i007) and a single guessed cell settles ~5 more, so single-cell DFS cannot
  reach a solution in any affordable budget. Simulated annealing over a
  min-Hamming-distance energy stalls around energy ~380 of 1,600 — also not
  a path to those puzzles in 60 s. The solver therefore banks the six
  smaller puzzles and spends only a bounded probe on the four large ones.
- A scored set drawn harder than practice could cost the medium puzzles
  more work; the global 600k cap keeps the run inside the wall regardless.

## License

MIT — see `LICENSE`.

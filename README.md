# nonogram-solver — exact line propagation, belief propagation, search

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ozzyozomg/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ozzyozomg/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.
`main.ts` (Node 22, no dependencies) reads every `/input/<id>/puzzle.txt` and
writes `/output/<id>/solution.txt`.

How it works:

- **Exact line solving** — each row/column is solved by a DP over a block
  automaton (forward/backward reachable states), so every cell that is filled
  or empty in *all* placements of the line is forced, and impossible lines
  are detected immediately.
- **Belief propagation** — rows and columns exchange per-cell messages
  (weighted automaton DPs); the most confident cells are fixed in batches,
  each batch checked by exact propagation, with tabu backtracking when a
  batch contradicts. Several parameter sets are tried.
- **Probing + depth-first search** as a fallback: unknown cells in the
  tightest lines are tried both ways, whole placements are branched on
  when a line has few of them, and BP beliefs order the values.
- **Deterministic budgets** — effort is counted in line-solves, never read
  from the clock, so two runs write identical bytes. Smaller puzzles are
  solved first and unused budget rolls forward.

Run locally against a practice set:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

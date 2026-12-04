# Nonogram solver

Solves every puzzle in the input directory: exact line propagation with a
bitmask line automaton, belief-propagation-guided decimation, and a probing
depth-first search. Work is budgeted by operation count (never the clock),
so repeated runs are byte-identical.

Run: `node main.ts` with `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` set.

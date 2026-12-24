# Lyapunov equations and principal angles in subspace identification

A Lean 4 proof of the conjecture of Katrien De Cock and Bart De Moor on the solution of a Lyapunov
equation: $P^{-1}RQ^{-1}R^T$ and $(I_n+PQ)^{-1}$ have the same eigenvalues.

| | |
|---|---|
| Source | Problem 9.1, pp. 287–288, in *Unsolved Problems in Mathematical Systems and Control Theory* |
| Registered statement | [ctrl:2612.00005v3](https://lean-controls-site-staging.adam-thorpe-g.workers.dev/problems/2612.00005v3) |
| Result | Proved |
| Lean and Mathlib | v4.37.1 |

The proof gives equality of the characteristic polynomials, so the algebraic multiplicities agree as
well. It does not address the similarity of the two matrices, which the source tests numerically on p. 288.

## Contents

| Path | Content |
|---|---|
| [SOLUTION.md](SOLUTION.md) | Explanation of the proof |
| [Solution.lean](Solution.lean) | The final theorem, `solution : CTRL0005.Problem` |
| [Solution/](Solution) | Supporting results, copied from the lean-controls library with adjusted imports |
| [certify.yml](.github/workflows/certify.yml) | The workflow that checks the proof |

## Verify the proof

The [Actions tab](https://github.com/ajthor/lean-solution-lyapunov-eigenvalues/actions) shows the checks run on GitHub.

To check the proof locally, set up
[lean-controls-checker](https://github.com/ajthor/lean-controls-checker#run-the-checker-locally) and run this
command from its folder, with this repository cloned beside it:

```bash
python3 checker.py check \
  --registry https://lean-controls-site-staging.adam-thorpe-g.workers.dev \
  --problem 2612.00005v3 \
  --solution ../lean-solution-lyapunov-eigenvalues --out out --no-sandbox
```

The result is written to `out/result.json`.

## License

No license has been chosen yet.

---
title: The two matrices from the Lyapunov equations have the same eigenvalues
authors: lean-controls contributors
ai-use: Written with an AI assistant
steps:
  - Matrix.exists_factor_of_nonResonant
  - Matrix.charpoly_eq_of_factor
  - Matrix.deCockDeMoor_one
  - solution_SameEigenvalues
---

The answer is yes: both matrices have the same characteristic polynomial.

## Idea of the proof

Let $p$ be the characteristic polynomial of $A + vw^\top$ and $q$ its reversal. The assumption on the
eigenvalues makes $q(A)$ invertible, so $B = q(A)^{-1} p(A)$ makes sense.

Both $R Q^{-1} R^\top$ and $B Q^{-1} B^\top$ equal $P - B P B^\top$, because in each case the two sides solve
the same linear equation, which has at most one solution. With this, the two matrices in the question
take the forms $XY$ and $YX$, and these have the same characteristic polynomial.

## Earlier work

Two preprints from 2026 report proofs: Gillberg and Löfberg (arXiv:2608.24405) and Humpherys
(arXiv:2608.29479). One step here is due to Gillberg and Löfberg. The rest was found independently.

## Limitations

This is the case of vectors $v$ and $w$. With two columns in place of each, the claim is false. The part
`Similar` is not solved here.

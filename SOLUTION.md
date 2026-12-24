---
title: The two matrices from the Lyapunov equation have the same eigenvalues
authors: lean-controls contributors
license: Apache-2.0
ai-use: Written with an AI assistant
steps:
  - Matrix.exists_factor_of_nonResonant
  - Matrix.charpoly_eq_of_factor
  - Matrix.deCockDeMoor_one
  - solution
---

Under the hypotheses of De Cock and De Moor’s conjecture (Problem 9.1), $P^{-1}RQ^{-1}R^T$ and $(I_n+PQ)^{-1}$ have the same characteristic polynomial, hence the same eigenvalues with algebraic multiplicities.

## Idea of the proof

Expand equation (1) by block multiplication. Writing $D=A+vw^T$, its upper left,
upper right and lower right blocks give $P=APA^T+vv^T$, $R=ARD+vw^T$
and $Q=D^TQD+ww^T$. The proof uses these consequences of the given block equation.

Let $p$ be the characteristic polynomial of $A + vw^\top$ and $q$ its reversal. The assumption on the
eigenvalues makes $q(A)$ invertible, so $B = q(A)^{-1} p(A)$ makes sense.

Both $R Q^{-1} R^\top$ and $B Q^{-1} B^\top$ equal $P - B P B^\top$, because in each case the two sides solve
the same linear equation, which has at most one solution. With this, the two matrices in the question
take the forms $XY$ and $YX$, and these have the same characteristic polynomial.

## Earlier work

Two preprints from 2026 report proofs: Gillberg and Löfberg (arXiv:2608.24405) and Humpherys
(arXiv:2608.29479). One step here is due to Gillberg and Löfberg. The rest was found independently.

## Limitations

This is the case of vectors $v$ and $w$. With two columns in place of each, the claim is false. The conjecture
asks for equality of eigenvalues. Similarity is a stronger question.

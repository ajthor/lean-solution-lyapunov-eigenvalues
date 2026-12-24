import Problem
import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.Factor

/-! # The two matrices have the same eigenvalues -/

open Matrix

/-- De Cock and De Moor’s conjecture, with the block equation (1) as hypothesis. -/
theorem solution : CTRL0005.Problem := by
  intro n A v w P Q R h
  have hV (a b : Fin n → ℝ) :
      replicateCol (Fin 1) a * (replicateCol (Fin 1) b)ᵀ = vecMulVec a b := by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply]
  have hb : vecMulVec (Sum.elim v w) (Sum.elim v w) =
      fromBlocks (vecMulVec v v) (vecMulVec v w) (vecMulVec w v) (vecMulVec w w) := by
    ext (i | i) (j | j) <;> rfl
  have eq := h.lyapunov
  simp only [hb, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, fromBlocks_inj] at eq
  refine deCockDeMoor_one n A (replicateCol (Fin 1) v) (replicateCol (Fin 1) w) P Q R ?_ ?_
    ((isUnit_iff_isUnit_det _).1 h.isUnit_P) ((isUnit_iff_isUnit_det _).1 h.isUnit_Q)
    ((isUnit_iff_isUnit_det _).1 h.isUnit_one_add)
  · rw [hV]; exact h.mul_ne_one
  · exact ⟨by rw [hV]; exact eq.1, by rw [hV]; exact eq.2.1, by rw [hV, hV]; exact eq.2.2.2⟩

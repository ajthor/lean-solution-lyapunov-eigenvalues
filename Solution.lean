import Problem
import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.Factor

/-! # The two matrices have the same eigenvalues -/

open Matrix

/-- The case of one input column of `Matrix.DeCockDeMoor`, with the vectors written as columns. -/
theorem solution_SameEigenvalues : CTRL0005.SameEigenvalues := by
  intro n A v w P Q R h
  have hV (a b : Fin n → ℝ) :
      replicateCol (Fin 1) a * (replicateCol (Fin 1) b)ᵀ = vecMulVec a b := by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply]
  refine deCockDeMoor_one n A (replicateCol (Fin 1) v) (replicateCol (Fin 1) w) P Q R ?_ ?_
    ((isUnit_iff_isUnit_det _).1 h.isUnit_P) ((isUnit_iff_isUnit_det _).1 h.isUnit_Q)
    ((isUnit_iff_isUnit_det _).1 h.isUnit_one_add)
  · rw [hV]; exact h.mul_ne_one
  · exact ⟨by rw [hV]; exact h.eq_P, by rw [hV]; exact h.eq_R, by rw [hV, hV]; exact h.eq_Q⟩

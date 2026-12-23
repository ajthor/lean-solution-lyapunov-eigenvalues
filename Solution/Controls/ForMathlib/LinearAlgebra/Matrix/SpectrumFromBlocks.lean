module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# The spectrum of a block diagonal real matrix

The complex eigenvalues of `diag (A, D)` are those of `A` together with those of `D`.
-/

@[expose] public section

namespace Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

private lemma algebraMap_sub_fromBlocks (A D : Matrix k k ℝ) (a : ℂ) :
    algebraMap ℂ (Matrix (k ⊕ k) (k ⊕ k) ℂ) a - (fromBlocks A 0 0 D).map (algebraMap ℝ ℂ) =
      fromBlocks (algebraMap ℂ (Matrix k k ℂ) a - A.map (algebraMap ℝ ℂ)) 0 0
        (algebraMap ℂ (Matrix k k ℂ) a - D.map (algebraMap ℝ ℂ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.algebraMap_matrix_apply]

/-- The eigenvalues of a block diagonal matrix are those of its two blocks. -/
theorem mem_spectrum_fromBlocks_iff (A D : Matrix k k ℝ) (a : ℂ) :
    a ∈ spectrum ℂ ((fromBlocks A 0 0 D).map (algebraMap ℝ ℂ)) ↔
      a ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∨ a ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  simp only [spectrum.mem_iff, algebraMap_sub_fromBlocks, Matrix.isUnit_iff_isUnit_det,
    det_fromBlocks_zero₁₂, IsUnit.mul_iff]
  tauto

end Matrix

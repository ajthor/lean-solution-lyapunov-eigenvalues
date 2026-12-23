module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.NormNum

/-!
# Non-resonant matrices

The Stein equation, or discrete-time Lyapunov equation, `X = M X Mᵀ + C` has a unique solution
`X` for every `C` exactly when no two eigenvalues `a, b` of `M` (over `ℂ`, possibly equal)
satisfy `a b = 1`. This file names that condition. It writes the equation itself inline wherever
it is used and gives it no name.

The eigenvalues over `ℂ` are the elements of the spectrum of the complexified matrix
`M.map (algebraMap ℝ ℂ)`, as for `Matrix.IsHurwitz`.

## Main definitions

* `Matrix.NonResonant M`: no product of two complex eigenvalues of `M` equals `1`.

## Main results

* `Matrix.nonResonant_iff_charpoly`: the same condition on the roots of the characteristic
  polynomial.
* `Matrix.NonResonant.det_one_sub_ne_zero`: a non-resonant matrix does not have the eigenvalue
  `1`, so `1 - M` is invertible.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The real square matrix `M` is non-resonant when no two of its eigenvalues over `ℂ` multiply
to `1`: for all `a, b` in the spectrum of the complexified matrix `M.map (algebraMap ℝ ℂ)`, with
`a = b` allowed, `a * b ≠ 1`. This is the classical condition for the Stein equation
`X = M X Mᵀ + C` to have a unique solution for every `C`. It holds, for instance, when every
eigenvalue has modulus less than `1`. -/
def NonResonant (M : Matrix k k ℝ) : Prop :=
  ∀ a ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ∀ b ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), a * b ≠ 1

/-- An equivalent formulation with the characteristic polynomial: `M` is non-resonant if and only
if no two complex roots of the characteristic polynomial of `M` multiply to `1`. -/
theorem nonResonant_iff_charpoly {M : Matrix k k ℝ} :
    M.NonResonant ↔ ∀ a b : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot a →
      (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot b → a * b ≠ 1 := by
  simp only [NonResonant, mem_spectrum_iff_isRoot_charpoly, charpoly_map]
  exact ⟨fun h a b ha hb ↦ h a ha b hb, fun h a ha b hb ↦ h a b ha hb⟩

/-- A diagonal matrix is non-resonant if and only if no two of its diagonal entries multiply
to `1`. -/
theorem nonResonant_diagonal_iff {d : k → ℝ} :
    (diagonal d).NonResonant ↔ ∀ i j, d i * d j ≠ 1 := by
  rw [NonResonant, diagonal_map (map_zero _), spectrum_diagonal]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← map_mul, ← map_one (algebraMap ℝ ℂ), Ne, (algebraMap ℝ ℂ).injective.eq_iff]

/-- A non-resonant matrix does not have the eigenvalue `1`, since `1 * 1 = 1`. So `1 - M` is
invertible. -/
theorem NonResonant.det_one_sub_ne_zero {M : Matrix k k ℝ} (h : M.NonResonant) :
    (1 - M).det ≠ 0 := by
  have h1 : (1 : ℂ) ∉ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := fun h1 ↦ h 1 h1 1 h1 (mul_one 1)
  rw [spectrum.notMem_iff, map_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h1
  intro h0
  apply h1
  rw [← map_one (M := Matrix k k ℝ) (f := (algebraMap ℝ ℂ).mapMatrix), RingHom.mapMatrix_apply,
    ← Matrix.map_sub _ (map_sub _), ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

/-- `diag (1/2, 3/2)` is non-resonant: the products of its eigenvalues are `1/4`, `3/4` and
`9/4`. -/
example : (diagonal ![1 / 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).NonResonant := by
  rw [nonResonant_diagonal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `diag (-1)` is not non-resonant: the eigenvalue `-1` times itself is `1`. -/
example : ¬ (diagonal ![-1] : Matrix (Fin 1) (Fin 1) ℝ).NonResonant := by
  rw [nonResonant_diagonal_iff]
  push Not
  exact ⟨0, 0, by norm_num⟩

/-- The classic false claim "a matrix without eigenvalues on the unit circle is non-resonant"
fails: `diag (2, 1/2)` has no eigenvalue of modulus `1`, but `2 * (1/2) = 1`. -/
example : (∀ z ∈ spectrum ℂ ((diagonal ![2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ)), ‖z‖ ≠ 1) ∧
    ¬ (diagonal ![2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).NonResonant := by
  refine ⟨?_, ?_⟩
  · rw [diagonal_map (map_zero _), spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num
  · rw [nonResonant_diagonal_iff]
    push Not
    exact ⟨0, 1, by norm_num⟩

end Matrix

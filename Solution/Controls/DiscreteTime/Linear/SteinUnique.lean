module

public import Solution.Controls.DiscreteTime.Linear.Stein
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Uniqueness for the one-sided Stein equation

If `X = A X M` then `r(A) X = 0`, where `r` is the reverse of the characteristic polynomial of `M`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {K : Type*} [Field K] {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k]

/-- If `X = A X M` then `X = Aʲ X Mʲ` for every `j`. -/
theorem eq_pow_mul_mul_pow {A : Matrix m m K} {M : Matrix k k K} {X : Matrix m k K}
    (h : X = A * X * M) (j : ℕ) : X = A ^ j * X * M ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc X = A * X * M := h
      _ = A * (A ^ j * X * M ^ j) * M := by rw [← ih]
      _ = A ^ (j + 1) * X * M ^ (j + 1) := by
        rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]

/-- If `X = A X M`, then `r(A) X = 0` for the reverse `r` of the characteristic polynomial of
`M`. -/
theorem aeval_reverse_charpoly_mul_eq_zero {A : Matrix m m K} {M : Matrix k k K}
    {X : Matrix m k K} (h : X = A * X * M) :
    aeval A M.charpoly.reverse * X = 0 := by
  set N := Fintype.card k with hN
  have hdeg : M.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim M
  have hrdeg : M.charpoly.reverse.natDegree < N + 1 :=
    Nat.lt_succ_of_le (hdeg ▸ Polynomial.reverse_natDegree_le _)
  have hcoeff : ∀ j ∈ Finset.range (N + 1),
      M.charpoly.reverse.coeff j = M.charpoly.coeff (N - j) := fun j hj => by
    rw [Polynomial.coeff_reverse, hdeg,
      Polynomial.revAt_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have hA : ∀ j ∈ Finset.range (N + 1), A ^ j * X = A ^ N * X * M ^ (N - j) := fun j hj => by
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    conv_lhs => rw [eq_pow_mul_mul_pow h (N - j)]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_add, Nat.add_sub_cancel' hj']
  have hχ : aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range' hrdeg, Matrix.sum_mul]
  have e : ∑ j ∈ Finset.range (N + 1), M.charpoly.reverse.coeff j • A ^ j * X =
      ∑ j ∈ Finset.range (N + 1), A ^ N * X * (M.charpoly.coeff (N - j) • M ^ (N - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcoeff j hj, Matrix.smul_mul, hA j hj, Matrix.mul_smul]
  have hr : ∑ j ∈ Finset.range (N + 1), M.charpoly.coeff (N - j) • M ^ (N - j) =
      ∑ i ∈ Finset.range (N + 1), M.charpoly.coeff i • M ^ i := by
    simpa using Finset.sum_range_reflect (fun i => M.charpoly.coeff i • M ^ i) (N + 1)
  rw [e, ← Matrix.mul_sum, hr,
    ← Polynomial.aeval_eq_sum_range' (by omega : M.charpoly.natDegree < N + 1), hχ, Matrix.mul_zero]

/-- The factor `r(A)` is invertible when no eigenvalue of `A` times an eigenvalue of `M` is one. -/
theorem isUnit_aeval_reverse_charpoly {A : Matrix m m ℂ} {M : Matrix k k ℂ}
    (hN : ∀ a ∈ spectrum ℂ A, ∀ b ∈ spectrum ℂ M, a * b ≠ 1) :
    IsUnit (aeval A M.charpoly.reverse) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact isUnit_of_subsingleton _
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have h0 : (0 : ℂ) ∉ spectrum ℂ (aeval A M.charpoly.reverse) := by
    rw [spectrum.map_polynomial_aeval_of_nonempty A _ hne]
    rintro ⟨a, ha, h⟩
    have hev : eval a M.charpoly.reverse = (1 - a • M).det := by
      rw [Matrix.reverse_charpoly, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom,
        RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
      all_goals ring
    have hdet : (1 - a • M).det = 0 := hev ▸ h
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hdet
    have hM : a⁻¹ ∈ spectrum ℂ M := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      have e : 1 - a • M = a • (a⁻¹ • (1 : Matrix k k ℂ) - M) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      rw [e, Matrix.det_smul] at hdet
      have := (mul_eq_zero.1 hdet).resolve_left (pow_ne_zero _ ha0)
      rw [← this]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.algebraMap_matrix_apply]
    exact hN a ha a⁻¹ hM (mul_inv_cancel₀ ha0)
  rw [spectrum.notMem_iff] at h0
  simpa using h0.neg

/-- Uniqueness over `ℂ`: if no eigenvalue of `A` times an eigenvalue of `M` is one, then
`X = A X M` forces `X = 0`. -/
theorem eq_zero_of_eq_mul_mul_complex {A : Matrix m m ℂ} {M : Matrix k k ℂ} {X : Matrix m k ℂ}
    (hN : ∀ a ∈ spectrum ℂ A, ∀ b ∈ spectrum ℂ M, a * b ≠ 1) (h : X = A * X * M) : X = 0 := by
  obtain ⟨u, hu⟩ := isUnit_aeval_reverse_charpoly hN
  have h0 := aeval_reverse_charpoly_mul_eq_zero h
  rw [← hu] at h0
  simpa using congrArg (fun Y => (↑u⁻¹ : Matrix m m ℂ) * Y) h0

/-- Uniqueness for real matrices: if no complex eigenvalue of `A` times a complex eigenvalue of `M`
is one, then `X = A X M` forces `X = 0`. -/
theorem eq_zero_of_eq_mul_mul {A : Matrix m m ℝ} {M : Matrix k k ℝ} {X : Matrix m k ℝ}
    (hN : ∀ a ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ∀ b ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)),
      a * b ≠ 1)
    (h : X = A * X * M) : X = 0 := by
  have h' : X.map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * X.map (algebraMap ℝ ℂ) *
      M.map (algebraMap ℝ ℂ) := by
    conv_lhs => rw [h]
    rw [Matrix.map_mul (f := algebraMap ℝ ℂ), Matrix.map_mul (f := algebraMap ℝ ℂ)]
  have := eq_zero_of_eq_mul_mul_complex hN h'
  exact Matrix.map_injective (algebraMap ℝ ℂ).injective (by simpa using this)

/-- For a non-resonant `M`, the Stein operator `X ↦ X - M X Mᵀ` is injective. -/
theorem NonResonant.stein_injective {M : Matrix k k ℝ} (hM : M.NonResonant)
    {X Y : Matrix k k ℝ} (h : X - M * X * Mᵀ = Y - M * Y * Mᵀ) : X = Y := by
  have h0 : X - Y = M * (X - Y) * Mᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact sub_eq_sub_iff_sub_eq_sub.1 h
  refine sub_eq_zero.1 (eq_zero_of_eq_mul_mul ?_ h0)
  intro a ha b hb
  rw [Matrix.transpose_map] at hb; rw [Matrix.spectrum_transpose] at hb
  exact hM a ha b hb

/-- Real version of `isUnit_aeval_reverse_charpoly`: if no complex eigenvalue of `A` times a
complex eigenvalue of `M` is one, then `r(A)` is invertible, where `r` is the reverse of the
characteristic polynomial of `M`. -/
theorem isUnit_aeval_reverse_charpoly_real {A : Matrix m m ℝ} {M : Matrix k k ℝ}
    (hN : ∀ a ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ∀ b ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)),
      a * b ≠ 1) :
    IsUnit (aeval A M.charpoly.reverse) := by
  have h := isUnit_aeval_reverse_charpoly hN
  have hrev : (M.charpoly.reverse).map (algebraMap ℝ ℂ) =
      ((M.map (algebraMap ℝ ℂ)).charpoly).reverse := by
    rw [charpoly_map M (algebraMap ℝ ℂ)]
    simp [Polynomial.reverse, reflect_map, natDegree_map]
  rw [← hrev, aeval_map_algebraMap] at h
  have hφ := aeval_algHom_apply (AlgHom.mapMatrix (m := m) (Algebra.ofId ℝ ℂ)) A
    (M.charpoly.reverse)
  have hmap : (AlgHom.mapMatrix (m := m) (Algebra.ofId ℝ ℂ)) A = A.map (algebraMap ℝ ℂ) := rfl
  rw [hmap] at hφ
  rw [hφ] at h
  have hd : IsUnit (((AlgHom.mapMatrix (m := m) (Algebra.ofId ℝ ℂ))
      (aeval A M.charpoly.reverse)).det) := (isUnit_iff_isUnit_det _).1 h
  have hd2 : ((AlgHom.mapMatrix (m := m) (Algebra.ofId ℝ ℂ))
      (aeval A M.charpoly.reverse)).det = algebraMap ℝ ℂ (aeval A M.charpoly.reverse).det :=
    (RingHom.map_det (algebraMap ℝ ℂ) _).symm
  rw [hd2] at hd
  rw [isUnit_iff_ne_zero] at hd
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  apply hd
  rw [h0, map_zero]

end Matrix

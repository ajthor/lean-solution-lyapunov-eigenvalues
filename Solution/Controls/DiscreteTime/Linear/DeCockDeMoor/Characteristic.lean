module

public import Mathlib.Basic.Real.Basic
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.MatrixDeterminantLemma
public import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.AdjCoeff
import Mathlib.Tactic.LinearCombination

/-!
# Coefficient identities for the adjugate of `X - M`

For `M = A + v wᵀ` the characteristic polynomial of `M` evaluated at `A` is
`-∑ k, Aᵏ v (wᵀ adjCoeff M k)`, and the characteristic polynomials of `A` and `M` differ by
`wᵀ adj(X - M) v`. A further sum over the coefficients solves a Stein equation whose right side is
`q(A) v wᵀ` with `q` the reverse of the characteristic polynomial.
-/

@[expose] public section

namespace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Polynomial

omit [DecidableEq ι] in
private lemma coeff_fsum (f : ι → ℝ[X]) (k : ℕ) :
    (∑ c, f c).coeff k = ∑ c, (f c).coeff k :=
  map_sum (lcoeff ℝ k) f _

private lemma charmatrix_mul_apply (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι) :
    (charmatrix M * N) a b = X * N a b - ∑ c, C (M a c) * N c b := by
  rw [Matrix.mul_apply]
  simp only [charmatrix_apply, diagonal_apply, sub_mul, Finset.sum_sub_distrib]
  simp [ite_mul]

private lemma mul_charmatrix_apply (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι) :
    (N * charmatrix M) a b = X * N a b - ∑ c, N a c * C (M c b) := by
  rw [Matrix.mul_apply]
  simp only [charmatrix_apply, diagonal_apply, mul_sub, Finset.sum_sub_distrib]
  simp [mul_ite, mul_comm]

private lemma coeff_charmatrix_mul_succ (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι)
    (k : ℕ) : ((charmatrix M * N) a b).coeff (k + 1) =
      (N a b).coeff k - ∑ c, M a c * (N c b).coeff (k + 1) := by
  rw [charmatrix_mul_apply, coeff_sub, coeff_X_mul, coeff_fsum]
  simp

private lemma coeff_charmatrix_mul_zero (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι) :
    ((charmatrix M * N) a b).coeff 0 = -∑ c, M a c * (N c b).coeff 0 := by
  rw [charmatrix_mul_apply, coeff_sub, coeff_fsum]
  simp

private lemma coeff_mul_charmatrix_succ (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι)
    (k : ℕ) : ((N * charmatrix M) a b).coeff (k + 1) =
      (N a b).coeff k - ∑ c, (N a c).coeff (k + 1) * M c b := by
  rw [mul_charmatrix_apply, coeff_sub, coeff_X_mul, coeff_fsum]
  simp

private lemma coeff_mul_charmatrix_zero (M : Matrix ι ι ℝ) (N : Matrix ι ι ℝ[X]) (a b : ι) :
    ((N * charmatrix M) a b).coeff 0 = -∑ c, (N a c).coeff 0 * M c b := by
  rw [mul_charmatrix_apply, coeff_sub, coeff_fsum]
  simp

private lemma coeff_charpoly_smul_one (M : Matrix ι ι ℝ) (a b : ι) (k : ℕ) :
    (((charmatrix M).det • (1 : Matrix ι ι ℝ[X])) a b).coeff k =
      (M.charpoly.coeff k • (1 : Matrix ι ι ℝ)) a b := by
  by_cases h : a = b <;> simp [h, charpoly]

/-- Left recursion for the coefficients of `adj (X - M)`. -/
theorem adjCoeff_sub_mul_succ (M : Matrix ι ι ℝ) (j : ℕ) :
    adjCoeff M j - M * adjCoeff M (j + 1) = M.charpoly.coeff (j + 1) • (1 : Matrix ι ι ℝ) := by
  ext a b
  have h := congrArg (fun P : Matrix ι ι ℝ[X] => (P a b).coeff (j + 1))
    (mul_adjugate (charmatrix M))
  simp only [coeff_charmatrix_mul_succ, coeff_charpoly_smul_one] at h
  simpa [matPolyEquiv_coeff_apply, Matrix.mul_apply] using h

/-- Left recursion at the bottom. -/
theorem mul_adjCoeff_zero (M : Matrix ι ι ℝ) :
    -(M * adjCoeff M 0) = M.charpoly.coeff 0 • (1 : Matrix ι ι ℝ) := by
  ext a b
  have h := congrArg (fun P : Matrix ι ι ℝ[X] => (P a b).coeff 0)
    (mul_adjugate (charmatrix M))
  simp only [coeff_charmatrix_mul_zero, coeff_charpoly_smul_one] at h
  simpa [matPolyEquiv_coeff_apply, Matrix.mul_apply] using h

/-- Right recursion for the coefficients of `adj (X - M)`. -/
theorem adjCoeff_sub_succ_mul (M : Matrix ι ι ℝ) (j : ℕ) :
    adjCoeff M j - adjCoeff M (j + 1) * M = M.charpoly.coeff (j + 1) • (1 : Matrix ι ι ℝ) := by
  ext a b
  have h := congrArg (fun P : Matrix ι ι ℝ[X] => (P a b).coeff (j + 1))
    (adjugate_mul (charmatrix M))
  simp only [coeff_mul_charmatrix_succ, coeff_charpoly_smul_one] at h
  simpa [matPolyEquiv_coeff_apply, Matrix.mul_apply] using h

/-- Right recursion at the bottom. -/
theorem adjCoeff_zero_mul (M : Matrix ι ι ℝ) :
    -(adjCoeff M 0 * M) = M.charpoly.coeff 0 • (1 : Matrix ι ι ℝ) := by
  ext a b
  have h := congrArg (fun P : Matrix ι ι ℝ[X] => (P a b).coeff 0)
    (adjugate_mul (charmatrix M))
  simp only [coeff_mul_charmatrix_zero, coeff_charpoly_smul_one] at h
  simpa [matPolyEquiv_coeff_apply, Matrix.mul_apply] using h

private lemma adjCoeff_eventually_zero (M : Matrix ι ι ℝ) :
    ∃ N : ℕ, ∀ j, N ≤ j → adjCoeff M j = 0 := by
  refine ⟨Finset.univ.sup (fun a : ι => Finset.univ.sup fun b : ι =>
    ((charmatrix M).adjugate a b).natDegree) + 1, fun j hj => ?_⟩
  ext a b
  have h1 : ((charmatrix M).adjugate a b).natDegree ≤ Finset.univ.sup (fun a : ι =>
      Finset.univ.sup fun b : ι => ((charmatrix M).adjugate a b).natDegree) :=
    le_trans (Finset.le_sup (f := fun b : ι => ((charmatrix M).adjugate a b).natDegree)
      (Finset.mem_univ b))
      (Finset.le_sup (f := fun a : ι => Finset.univ.sup fun b : ι =>
        ((charmatrix M).adjugate a b).natDegree) (Finset.mem_univ a))
  rw [matPolyEquiv_coeff_apply, Matrix.zero_apply]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The coefficient matrices of `adj (X - M)` vanish from the dimension on. -/
theorem adjCoeff_eq_zero (M : Matrix ι ι ℝ) {j : ℕ} (hj : Fintype.card ι ≤ j) :
    adjCoeff M j = 0 := by
  obtain ⟨N, hN⟩ := adjCoeff_eventually_zero M
  have key : ∀ m j : ℕ, Fintype.card ι ≤ j → N ≤ j + m → adjCoeff M j = 0 := by
    intro m
    induction m with
    | zero => intro j _ h; exact hN j (by omega)
    | succ m ih =>
      intro j hj h
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 := adjCoeff_sub_mul_succ M j
      have h3 : M.charpoly.coeff (j + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; omega)
      rw [h1, h3] at h2
      simpa using h2
  exact key N j hj (by omega)

/-- The top coefficient matrix of `adj (X - M)` is the identity. -/
theorem adjCoeff_pred_card (M : Matrix ι ι ℝ) (h : 0 < Fintype.card ι) :
    adjCoeff M (Fintype.card ι - 1) = 1 := by
  have h1 := adjCoeff_sub_mul_succ M (Fintype.card ι - 1)
  have h2 : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
  have h3 : M.charpoly.coeff (Fintype.card ι) = 1 := by
    have := (charpoly_monic M).coeff_natDegree
    rwa [charpoly_natDegree_eq_dim] at this
  rw [h2, adjCoeff_eq_zero M le_rfl, h3] at h1
  simpa using h1

omit [DecidableEq ι] in
private lemma vecMulVec_vecMul (v w : ι → ℝ) (C : Matrix ι ι ℝ) :
    vecMulVec v (w ᵥ* C) = vecMulVec v w * C := by
  ext a b
  simp [vecMulVec_apply, vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- The characteristic polynomial of `A + v wᵀ` evaluated at `A` (a Sherman-Morrison type
feedback formula). -/
theorem aeval_charpoly_eq_neg_sum {A M : Matrix ι ι ℝ} {v w : ι → ℝ}
    (hM : M = A + vecMulVec v w) :
    aeval A M.charpoly =
      -∑ k ∈ Finset.range (Fintype.card ι), A ^ k * vecMulVec v (w ᵥ* adjCoeff M k) := by
  have key : ∀ C : Matrix ι ι ℝ, M * C = A * C + vecMulVec v w * C := fun C => by
    rw [hM, add_mul]
  have hdeg : M.charpoly.natDegree < Fintype.card ι + 1 := by
    rw [charpoly_natDegree_eq_dim]; omega
  have e1 : ∀ k, M.charpoly.coeff (k + 1) • A ^ (k + 1) =
      A ^ (k + 1) * adjCoeff M k - A ^ (k + 1) * (M * adjCoeff M (k + 1)) := by
    intro k
    rw [← mul_sub, adjCoeff_sub_mul_succ, mul_smul_comm, mul_one]
  have e0 : M.charpoly.coeff 0 • A ^ 0 = -(M * adjCoeff M 0) := by
    rw [mul_adjCoeff_zero, pow_zero]
  have s1 := Finset.sum_range_succ' (fun k => A ^ k * (M * adjCoeff M k)) (Fintype.card ι)
  have s2 := Finset.sum_range_succ (fun k => A ^ k * (M * adjCoeff M k)) (Fintype.card ι)
  rw [adjCoeff_eq_zero M le_rfl, mul_zero, mul_zero, add_zero] at s2
  have s3 : ∑ k ∈ Finset.range (Fintype.card ι), A ^ k * (M * adjCoeff M k) =
      ∑ k ∈ Finset.range (Fintype.card ι), A ^ (k + 1) * adjCoeff M k +
      ∑ k ∈ Finset.range (Fintype.card ι), A ^ k * vecMulVec v (w ᵥ* adjCoeff M k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [key, mul_add, ← mul_assoc, ← pow_succ, vecMulVec_vecMul]
  rw [aeval_eq_sum_range' hdeg, Finset.sum_range_succ', e0]
  simp only [e1, Finset.sum_sub_distrib]
  simp only [pow_zero, one_mul] at s1
  have h : ∑ k ∈ Finset.range (Fintype.card ι), A ^ (k + 1) * (M * adjCoeff M (k + 1)) +
      M * adjCoeff M 0 = ∑ k ∈ Finset.range (Fintype.card ι), A ^ (k + 1) * adjCoeff M k +
      ∑ k ∈ Finset.range (Fintype.card ι), A ^ k * vecMulVec v (w ᵥ* adjCoeff M k) := by
    rw [← s1, s2, s3]
  have h2 := eq_sub_of_add_eq h
  rw [h2]
  abel

/-- The characteristic polynomial of `A` in terms of that of `M = A + v wᵀ`, coefficientwise.
Note the sign: `A.charpoly.coeff k = M.charpoly.coeff k + w ⬝ᵥ (adjCoeff M k *ᵥ v)`. -/
theorem coeff_charpoly_eq_add {A M : Matrix ι ι ℝ} {v w : ι → ℝ}
    (hM : M = A + vecMulVec v w) (k : ℕ) :
    A.charpoly.coeff k = M.charpoly.coeff k + w ⬝ᵥ (adjCoeff M k *ᵥ v) := by
  have hc : charmatrix A = charmatrix M +
      vecMulVec (fun i => C (v i)) (fun i => C (w i)) := by
    refine Matrix.ext fun a b => ?_
    rw [hM]
    simp only [Matrix.add_apply, charmatrix_apply, Matrix.vecMulVec_apply, map_add, map_mul]
    ring
  have h1 : A.charpoly = M.charpoly +
      (fun i => C (w i)) ⬝ᵥ ((charmatrix M).adjugate *ᵥ fun i => C (v i)) := by
    show (charmatrix A).det = _
    rw [hc, det_add_vecMulVec]
    rfl
  rw [h1, coeff_add]
  congr 1
  simp only [dotProduct, mulVec, coeff_fsum, coeff_C_mul, coeff_mul_C]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [matPolyEquiv_coeff_apply, Finset.mul_sum]

/-- A Stein-type identity: the sum `X = ∑ k, Aᵏ v wᵀ C_{n-1-k}` over the coefficient matrices of
`adj (X - M)` satisfies `X - A X M = (reverse of the characteristic polynomial of M)(A) v wᵀ`. -/
theorem stein_sum_adjCoeff (A M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    let X : Matrix ι ι ℝ := ∑ k ∈ Finset.range (Fintype.card ι),
      A ^ k * vecMulVec v (w ᵥ* adjCoeff M (Fintype.card ι - 1 - k))
    X - A * X * M = aeval A M.charpoly.reverse * vecMulVec v w := by
  intro X
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    exact Matrix.ext fun a => isEmptyElim a
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have hC : adjCoeff M m = 1 := by
    have := adjCoeff_pred_card M hpos
    rwa [hm, Nat.add_sub_cancel] at this
  have hrev : ∀ i, i ≤ m + 1 → M.charpoly.reverse.coeff i = M.charpoly.coeff (m + 1 - i) := by
    intro i hi
    rw [coeff_reverse, charpoly_natDegree_eq_dim, hm, revAt_le hi]
  have hp : M.charpoly.coeff (m + 1) = 1 := by
    have := (charpoly_monic M).coeff_natDegree
    rwa [charpoly_natDegree_eq_dim, hm] at this
  have hdeg : M.charpoly.reverse.natDegree < m + 1 + 1 := by
    have := reverse_natDegree_le M.charpoly
    rw [charpoly_natDegree_eq_dim, hm] at this
    omega
  obtain ⟨V, hV⟩ : ∃ V : Matrix ι ι ℝ, V = vecMulVec v w := ⟨_, rfl⟩
  rw [← hV]
  have hX : X = ∑ k ∈ Finset.range (m + 1), A ^ k * (V * adjCoeff M (m - k)) := by
    simp only [X, hm, Nat.add_sub_cancel, vecMulVec_vecMul, ← hV]
  have hAXM : A * X * M = ∑ k ∈ Finset.range (m + 1),
      A ^ (k + 1) * (V * (adjCoeff M (m - k) * M)) := by
    rw [hX, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  have hr : ∀ k, k < m → A ^ (k + 1) * (V * adjCoeff M (m - (k + 1))) -
      A ^ (k + 1) * (V * (adjCoeff M (m - k) * M)) =
        M.charpoly.coeff (m - k) • (A ^ (k + 1) * V) := by
    intro k hk
    have h1 := adjCoeff_sub_succ_mul M (m - (k + 1))
    have h2 : m - (k + 1) + 1 = m - k := by omega
    rw [h2] at h1
    rw [← mul_sub, ← mul_sub, h1, mul_smul_comm, mul_smul_comm, mul_one]
  have h0r : adjCoeff M 0 * M = -(M.charpoly.coeff 0 • (1 : Matrix ι ι ℝ)) :=
    neg_eq_iff_eq_neg.mp (adjCoeff_zero_mul M)
  have hg : A ^ (m + 1) * (V * (adjCoeff M (m - m) * M)) =
      -(M.charpoly.coeff 0 • (A ^ (m + 1) * V)) := by
    rw [Nat.sub_self, h0r, mul_neg, mul_neg, mul_smul_comm, mul_smul_comm, mul_one]
  have hf0 : A ^ 0 * (V * adjCoeff M (m - 0)) = V := by
    rw [Nat.sub_zero, hC, pow_zero, one_mul, mul_one]
  have hR : aeval A M.charpoly.reverse * V =
      ∑ k ∈ Finset.range m, M.charpoly.coeff (m - k) • (A ^ (k + 1) * V) + V +
        M.charpoly.coeff 0 • (A ^ (m + 1) * V) := by
    rw [aeval_eq_sum_range' hdeg, Finset.sum_mul, Finset.sum_range_succ', Finset.sum_range_succ]
    have e : ∑ k ∈ Finset.range m, (M.charpoly.reverse.coeff (k + 1) • A ^ (k + 1)) * V =
        ∑ k ∈ Finset.range m, M.charpoly.coeff (m - k) • (A ^ (k + 1) * V) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have : m + 1 - (k + 1) = m - k := by omega
      rw [smul_mul_assoc, hrev (k + 1) (by omega), this]
    rw [e, hrev (m + 1) le_rfl, hrev 0 (by omega), Nat.sub_self, Nat.sub_zero, hp, smul_mul_assoc,
      smul_mul_assoc, one_smul, pow_zero, one_mul, add_right_comm]
  have L1 := Finset.sum_range_succ' (fun k => A ^ k * (V * adjCoeff M (m - k))) m
  have L2 := Finset.sum_range_succ (fun k => A ^ (k + 1) * (V * (adjCoeff M (m - k) * M))) m
  have hs : ∑ k ∈ Finset.range m, A ^ (k + 1) * (V * adjCoeff M (m - (k + 1))) -
      ∑ k ∈ Finset.range m, A ^ (k + 1) * (V * (adjCoeff M (m - k) * M)) =
      ∑ k ∈ Finset.range m, M.charpoly.coeff (m - k) • (A ^ (k + 1) * V) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => hr k (Finset.mem_range.mp hk)
  rw [hR, hAXM, hX, L1, L2, hf0, hg, ← hs]
  abel

end Matrix

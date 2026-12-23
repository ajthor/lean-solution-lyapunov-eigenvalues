module

public import Mathlib.Basic.Real.Basic
public import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.Characteristic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.Embedding
public import Solution.Controls.DiscreteTime.Linear.SteinUnique
public import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The factorisation behind the De Cock-De Moor conjecture for one input

For `A₂ = A + v wᵀ` and Stein solutions `P`, `Q`, `R`, with `G = Q⁻¹`, `p = χ_{A₂}` and `q` its
reverse, put `B = q(A)⁻¹ p(A)`. Then `R G Rᵀ = B G Bᵀ = P - B P Bᵀ`, from which the conjecture
follows through `charpoly_eq_of_factor`.

## Main results

* `Matrix.exists_factor_of_nonResonant`: the factorisation.
* `Matrix.isUnit_one_add_mul_of_nonResonant`: `1 + P Q` is nonsingular.
* `Matrix.deCockDeMoor_one`: the conjecture for one input and every real `A`.
-/

@[expose] public section


namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Polynomial

/-- `p(A) y = -Σ_{k<n} (wᵀ C_k y) A^k v` for `M = A + v wᵀ`, `p = χ_M`, `C_k = adjCoeff M k`. -/
private theorem aeval_charpoly_mulVec {A M : Matrix ι ι ℝ} {v w : ι → ℝ}
    (hM : M = A + vecMulVec v w) (y : ι → ℝ) :
    aeval A M.charpoly *ᵥ y =
      -∑ k ∈ Finset.range (Fintype.card ι), (w ⬝ᵥ (adjCoeff M k *ᵥ y)) • (A ^ k *ᵥ v) := by
  rw [aeval_charpoly_eq_neg_sum hM, neg_mulVec, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, dotProduct_mulVec, op_smul_eq_smul]

/-- If `g` satisfies the coefficient identities of the dual determinant formula, then
`p(A) (d v + g) = (-1)ⁿ q(A) v`, with `p = χ_M`, `q` its reverse and `d = det M`. -/
private theorem aeval_charpoly_mulVec_hat {A M : Matrix ι ι ℝ} {v w g : ι → ℝ}
    (hM : M = A + vecMulVec v w)
    (hD : ∀ j, w ⬝ᵥ (adjCoeff M j *ᵥ g) =
      M.det * M.charpoly.coeff j - (-1 : ℝ) ^ Fintype.card ι * M.charpoly.reverse.coeff j) :
    aeval A M.charpoly *ᵥ (M.det • v + g) =
      ((-1 : ℝ) ^ Fintype.card ι) • (aeval A M.charpoly.reverse *ᵥ v) := by
  classical
  set n := Fintype.card ι with hn
  set p := M.charpoly with hp
  set a := A.charpoly with ha
  set q := p.reverse with hq
  set d := M.det with hd
  set ε : ℝ := (-1) ^ n with hε
  have hε2 : ε * ε = 1 := by rw [hε, ← pow_add, ← two_mul, pow_mul]; simp
  have hp0 : d = ε * p.coeff 0 := Matrix.det_eq_sign_charpoly_coeff M
  have hpdeg : p.natDegree = n := charpoly_natDegree_eq_dim M
  have hadeg : a.natDegree = n := charpoly_natDegree_eq_dim A
  have hqdeg : q.natDegree < n + 1 := by
    have : q.natDegree ≤ p.natDegree := reverse_natDegree_le p
    omega
  have hqn : q.coeff n = p.coeff 0 := by
    rw [hq, coeff_reverse, hpdeg, revAt_le (le_refl n)]; simp
  have hK2 : ∀ k, w ⬝ᵥ (adjCoeff M k *ᵥ v) = a.coeff k - p.coeff k := fun k => by
    rw [coeff_charpoly_eq_add hM k]; ring
  -- the coefficients of the combined vector
  have hcoef : ∀ k, w ⬝ᵥ (adjCoeff M k *ᵥ (d • v + g)) = d * a.coeff k - ε * q.coeff k :=
      fun k => by
    rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hK2, hD k]
    simp only [smul_eq_mul]
    ring
  rw [aeval_charpoly_mulVec hM]
  simp only [hcoef]
  have hsa : ∑ k ∈ Finset.range n, a.coeff k • (A ^ k *ᵥ v) = -(A ^ n *ᵥ v) := by
    have h0 : aeval A a = 0 := aeval_self_charpoly A
    rw [aeval_eq_sum_range' (by omega : a.natDegree < n + 1), Finset.sum_range_succ] at h0
    have h1 : a.coeff n = 1 := by
      have := (charpoly_monic A).coeff_natDegree
      rwa [hadeg] at this
    rw [h1, one_smul] at h0
    have := congrArg (fun X => X *ᵥ v) h0
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, zero_mulVec] at this
    exact eq_neg_of_add_eq_zero_left this
  have hsq : ∑ k ∈ Finset.range n, q.coeff k • (A ^ k *ᵥ v) =
      aeval A q *ᵥ v - p.coeff 0 • (A ^ n *ᵥ v) := by
    rw [aeval_eq_sum_range' hqdeg, Finset.sum_range_succ, hqn]
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
    abel
  have hsplit : ∑ k ∈ Finset.range n, (d * a.coeff k - ε * q.coeff k) • (A ^ k *ᵥ v) =
      d • ∑ k ∈ Finset.range n, a.coeff k • (A ^ k *ᵥ v) -
        ε • ∑ k ∈ Finset.range n, q.coeff k • (A ^ k *ᵥ v) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_smul, mul_smul, mul_smul]
  rw [hsplit, hsa, hsq]
  have hd' : d = ε * p.coeff 0 := hp0
  have : d • (A ^ n *ᵥ v) = ε • p.coeff 0 • (A ^ n *ᵥ v) := by rw [hd', mul_smul]
  simp only [smul_neg, smul_sub, neg_sub]
  rw [this]
  abel

/-- The second key identity: applying the reversed characteristic polynomial of `A + v wᵀ` at `A`
to `A R g` gives `d q(A) v - ε p(A) v`. -/
private theorem aeval_reverse_mulVec_stein {A M R : Matrix ι ι ℝ} {v w g : ι → ℝ}
    (hD : ∀ j, w ⬝ᵥ (adjCoeff M j *ᵥ g) =
      M.det * M.charpoly.coeff j - (-1 : ℝ) ^ Fintype.card ι * M.charpoly.reverse.coeff j)
    (hR : aeval A M.charpoly.reverse * R = ∑ k ∈ Finset.range (Fintype.card ι),
      A ^ k * vecMulVec v (w ᵥ* adjCoeff M (Fintype.card ι - 1 - k))) :
    aeval A M.charpoly.reverse *ᵥ (A *ᵥ (R *ᵥ g)) =
      M.det • (aeval A M.charpoly.reverse *ᵥ v) -
        ((-1 : ℝ) ^ Fintype.card ι) • (aeval A M.charpoly *ᵥ v) := by
  classical
  set n := Fintype.card ι with hn
  set p := M.charpoly with hp
  set q := p.reverse with hq
  set d := M.det with hd
  set ε : ℝ := (-1) ^ n with hε
  have hp0 : d = ε * p.coeff 0 := Matrix.det_eq_sign_charpoly_coeff M
  have hε2 : ε * ε = 1 := by rw [hε, ← pow_add, ← two_mul, pow_mul]; simp
  have hpdeg : p.natDegree = n := charpoly_natDegree_eq_dim M
  have hqc : ∀ j ≤ n, q.coeff j = p.coeff (n - j) := fun j hj => by
    rw [hq, coeff_reverse, hpdeg, revAt_le hj]
  have hqdeg : q.natDegree < n + 1 := by
    have : q.natDegree ≤ p.natDegree := reverse_natDegree_le p
    omega
  have hpn : p.coeff n = 1 := by
    have := (charpoly_monic M).coeff_natDegree
    rwa [hpdeg] at this
  have hcomm : aeval A q * A = A * aeval A q := by
    have := congrArg (aeval A) (mul_comm q X)
    simpa [map_mul] using this
  have h1 : aeval A q *ᵥ (A *ᵥ (R *ᵥ g)) =
      A *ᵥ ((∑ k ∈ Finset.range n, A ^ k * vecMulVec v (w ᵥ* adjCoeff M (n - 1 - k))) *ᵥ g) := by
    rw [← hR]
    simp only [mulVec_mulVec]
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h2 : (∑ k ∈ Finset.range n, A ^ k * vecMulVec v (w ᵥ* adjCoeff M (n - 1 - k))) *ᵥ g =
      ∑ k ∈ Finset.range n, (d * p.coeff (n - 1 - k) - ε * q.coeff (n - 1 - k)) • (A ^ k *ᵥ v) := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, op_smul_eq_smul,
      ← dotProduct_mulVec, hD]
  rw [h1, h2, mulVec_sum]
  have hq0 : q.coeff 0 = 1 := by rw [hqc 0 (Nat.zero_le _), Nat.sub_zero, hpn]
  have hterm : ∀ k ∈ Finset.range n,
      A *ᵥ ((d * p.coeff (n - 1 - k) - ε * q.coeff (n - 1 - k)) • (A ^ k *ᵥ v)) =
      (d * q.coeff (k + 1) - ε * p.coeff (k + 1)) • (A ^ (k + 1) *ᵥ v) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    have e1 : p.coeff (n - 1 - k) = q.coeff (k + 1) := by
      rw [hqc (k + 1) (by omega)]; congr 1; omega
    have e2 : q.coeff (n - 1 - k) = p.coeff (k + 1) := by
      rw [hqc (n - 1 - k) (by omega)]; congr 1; omega
    rw [e1, e2, mulVec_smul, mulVec_mulVec, ← pow_succ']
  rw [Finset.sum_congr rfl hterm]
  have hsq : aeval A q *ᵥ v = ∑ k ∈ Finset.range n, q.coeff (k + 1) • (A ^ (k + 1) *ᵥ v) + v := by
    rw [aeval_eq_sum_range' hqdeg, Finset.sum_range_succ', Matrix.add_mulVec, Matrix.sum_mulVec]
    simp [hq0, Matrix.smul_mulVec]
  have hsp : aeval A p *ᵥ v = ∑ k ∈ Finset.range n, p.coeff (k + 1) • (A ^ (k + 1) *ᵥ v) +
      p.coeff 0 • v := by
    rw [aeval_eq_sum_range' (by omega : p.natDegree < n + 1), Finset.sum_range_succ',
      Matrix.add_mulVec, Matrix.sum_mulVec]
    simp [Matrix.smul_mulVec]
  rw [hsq, hsp]
  have h3 : (∑ k ∈ Finset.range n, (d * q.coeff (k + 1) - ε * p.coeff (k + 1)) •
      (A ^ (k + 1) *ᵥ v)) = d • ∑ k ∈ Finset.range n, q.coeff (k + 1) • (A ^ (k + 1) *ᵥ v) -
      ε • ∑ k ∈ Finset.range n, p.coeff (k + 1) • (A ^ (k + 1) *ᵥ v) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_smul, mul_smul, mul_smul]
  rw [h3]
  have h4 : d • v = ε • p.coeff 0 • v := by rw [hp0, mul_smul]
  rw [smul_add, smul_add, h4]
  abel

end Matrix



namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If `B` commutes with `A`, `B z = ε v` and `G - A G Aᵀ + v vᵀ = z zᵀ`, `P = A P Aᵀ + v vᵀ`, then
`B G Bᵀ = P - B P Bᵀ`, provided the Stein operator of `A` is injective. -/
private theorem factor_b {A B G P : Matrix ι ι ℝ} {v z : ι → ℝ} {ε : ℝ} (hε : ε * ε = 1)
    (hAB : A * B = B * A) (hz : B *ᵥ z = ε • v)
    (hG : G - A * G * Aᵀ + vecMulVec v v = vecMulVec z z)
    (hP : P = A * P * Aᵀ + vecMulVec v v)
    (hInj : ∀ X Y : Matrix ι ι ℝ, X - A * X * Aᵀ = Y - A * Y * Aᵀ → X = Y) :
    B * G * Bᵀ = P - B * P * Bᵀ := by
  have hABt : Bᵀ * Aᵀ = Aᵀ * Bᵀ := by
    rw [← transpose_mul, ← transpose_mul, hAB]
  have hBzz : B * vecMulVec z z * Bᵀ = vecMulVec v v := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hz, smul_vecMulVec, vecMulVec_smul,
      smul_smul, hε, one_smul]
  have key : B * (G + P) * Bᵀ = P := by
    refine hInj _ _ ?_
    have h1 : B * (G + P) * Bᵀ - A * (B * (G + P) * Bᵀ) * Aᵀ =
        B * ((G - A * G * Aᵀ) + (P - A * P * Aᵀ)) * Bᵀ := by
      have : A * (B * (G + P) * Bᵀ) * Aᵀ = B * (A * (G + P) * Aᵀ) * Bᵀ := by
        calc A * (B * (G + P) * Bᵀ) * Aᵀ = (A * B) * (G + P) * (Bᵀ * Aᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = B * (A * (G + P) * Aᵀ) * Bᵀ := by
              rw [hAB, hABt]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [h1]
    have hP' : P - A * P * Aᵀ = vecMulVec v v := by
      rw [sub_eq_iff_eq_add']; exact hP
    have hG' : G - A * G * Aᵀ = vecMulVec z z - vecMulVec v v := by
      rw [← hG]; abel
    rw [hP', hG', sub_add_cancel, hBzz]
  rw [Matrix.mul_add, Matrix.add_mul] at key
  rw [eq_sub_iff_add_eq]
  exact key

omit [DecidableEq ι] in
private lemma mul_vecMulVec_mul' (M N : Matrix ι ι ℝ) (a b : ι → ℝ) :
    M * vecMulVec a b * N = vecMulVec (M *ᵥ a) (b ᵥ* N) := by
  rw [mul_vecMulVec, vecMulVec_mul]

omit [DecidableEq ι] in
/-- The second factorisation identity `R G Rᵀ = P - B P Bᵀ`. -/
private theorem factor_c1 {A A₂ R G P B : Matrix ι ι ℝ} {v w g : ι → ℝ} {d ε : ℝ} (hε : ε * ε = 1)
    (hR : R = A * R * A₂ + vecMulVec v w) (hS0 : G - A₂ * G * A₂ᵀ = vecMulVec g g)
    (hL4b : A₂ *ᵥ (G *ᵥ w) = d • g) (hL4c : w ⬝ᵥ (G *ᵥ w) = 1 - d ^ 2) (hGs : Gᵀ = G)
    (hKn : A *ᵥ (R *ᵥ g) = d • v - ε • (B *ᵥ v)) (hAB : A * B = B * A)
    (hP : P = A * P * Aᵀ + vecMulVec v v)
    (hInj : ∀ X Y : Matrix ι ι ℝ, X - A * X * Aᵀ = Y - A * Y * Aᵀ → X = Y) :
    R * G * Rᵀ = P - B * P * Bᵀ := by
  set x : ι → ℝ := A *ᵥ (R *ᵥ g) with hx
  have hX : R * G * Rᵀ = (A * R * A₂ + vecMulVec v w) * G * (A * R * A₂ + vecMulVec v w)ᵀ := by
    rw [← hR]
  have hA₂G : A₂ * G * A₂ᵀ = G - vecMulVec g g := by rw [← hS0]; abel
  have hwG : w ᵥ* G = G *ᵥ w := by rw [← mulVec_transpose, hGs]
  have hT1 : A * R * A₂ * G * (A * R * A₂)ᵀ = A * (R * G * Rᵀ) * Aᵀ - vecMulVec x x := by
    have : A * R * A₂ * G * (A * R * A₂)ᵀ = A * R * (A₂ * G * A₂ᵀ) * Rᵀ * Aᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, hA₂G, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, mul_vecMulVec_mul' (A * R) Rᵀ,
      vecMulVec_mul, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec]
    simp only [Matrix.mul_assoc, hx]
  have hT2 : A * R * A₂ * G * (vecMulVec v w)ᵀ = d • vecMulVec x v := by
    rw [transpose_vecMulVec, mul_vecMulVec]
    have : (A * R * A₂ * G) *ᵥ w = d • x := by
      simp only [← mulVec_mulVec, hL4b, mulVec_smul, hx]
    rw [this, smul_vecMulVec]
  have hT3 : vecMulVec v w * G * (A * R * A₂)ᵀ = d • vecMulVec v x := by
    rw [vecMulVec_mul, vecMulVec_mul]
    have : w ᵥ* G ᵥ* (A * R * A₂)ᵀ = d • x := by
      simp only [transpose_mul, ← vecMul_vecMul, vecMul_transpose, hwG, hL4b, mulVec_smul, hx]
    rw [this, vecMulVec_smul]
  have hT4 : vecMulVec v w * G * (vecMulVec v w)ᵀ = (1 - d ^ 2) • vecMulVec v v := by
    rw [transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, hwG, dotProduct_comm, hL4c,
      vecMulVec_smul]
  have hE : ∀ U E : Matrix ι ι ℝ, (U + E) * G * (U + E)ᵀ =
      U * G * Uᵀ + U * G * Eᵀ + E * G * Uᵀ + E * G * Eᵀ := fun U E => by
    simp only [transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
  have hBv : (d • v - x) = ε • (B *ᵥ v) := by rw [hKn]; abel
  have hY : (P - B * P * Bᵀ) - A * (P - B * P * Bᵀ) * Aᵀ =
      vecMulVec v v - vecMulVec (B *ᵥ v) (B *ᵥ v) := by
    have hABt : Bᵀ * Aᵀ = Aᵀ * Bᵀ := by rw [← transpose_mul, ← transpose_mul, hAB]
    have h1 : A * (B * P * Bᵀ) * Aᵀ = B * (A * P * Aᵀ) * Bᵀ := by
      calc A * (B * P * Bᵀ) * Aᵀ = (A * B) * P * (Bᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
        _ = B * (A * P * Aᵀ) * Bᵀ := by rw [hAB, hABt]; simp only [Matrix.mul_assoc]
    have h2 : P - A * P * Aᵀ = vecMulVec v v := by rw [sub_eq_iff_eq_add']; exact hP
    have h3 : B * vecMulVec v v * Bᵀ = vecMulVec (B *ᵥ v) (B *ᵥ v) := by
      rw [mul_vecMulVec_mul', vecMul_transpose]
    have : (P - B * P * Bᵀ) - A * (P - B * P * Bᵀ) * Aᵀ =
        (P - A * P * Aᵀ) - B * (P - A * P * Aᵀ) * Bᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, h1]; abel
    rw [this, h2, h3]
  have hXe : R * G * Rᵀ = A * (R * G * Rᵀ) * Aᵀ - vecMulVec x x + d • vecMulVec x v +
      d • vecMulVec v x + (1 - d ^ 2) • vecMulVec v v := by
    conv_lhs => rw [hX]
    rw [hE, hT1, hT2, hT3, hT4]
  have h' := congrArg (fun Z => Z - A * (R * G * Rᵀ) * Aᵀ) hXe
  refine hInj _ _ ?_
  rw [hY, h']
  have hxx : vecMulVec (B *ᵥ v) (B *ᵥ v) = vecMulVec (d • v - x) (d • v - x) := by
    rw [hBv, smul_vecMulVec, vecMulVec_smul, smul_smul, hε, one_smul]
  rw [hxx, sub_vecMulVec, vecMulVec_sub, vecMulVec_sub, smul_vecMulVec, vecMulVec_smul,
    smul_vecMulVec, vecMulVec_smul, smul_smul]
  module

omit [DecidableEq ι] in
/-- The Stein equation for the inverse of a rank-one Lyapunov solution, rewritten for
`A = A₂ - v wᵀ`:
`G - A G Aᵀ + v vᵀ = ẑ ẑᵀ` with `ẑ = d v + g`. -/
private theorem stein_hat {A A₂ G : Matrix ι ι ℝ} {v w g : ι → ℝ} {d : ℝ}
    (hA : A = A₂ - vecMulVec v w) (hS0 : G - A₂ * G * A₂ᵀ = vecMulVec g g)
    (hL4b : A₂ *ᵥ (G *ᵥ w) = d • g) (hL4c : w ⬝ᵥ (G *ᵥ w) = 1 - d ^ 2) (hGs : Gᵀ = G) :
    G - A * G * Aᵀ + vecMulVec v v = vecMulVec (d • v + g) (d • v + g) := by
  have hwG : w ᵥ* G = G *ᵥ w := by rw [← mulVec_transpose, hGs]
  have h1 : A₂ * G * (vecMulVec v w)ᵀ = d • vecMulVec g v := by
    rw [transpose_vecMulVec, mul_vecMulVec, ← mulVec_mulVec, hL4b, smul_vecMulVec]
  have h1' : (vecMulVec v w) * G * A₂ᵀ = d • vecMulVec v g := by
    rw [vecMulVec_mul, vecMulVec_mul, vecMul_transpose, hwG, hL4b, vecMulVec_smul]
  have h2 : vecMulVec v w * G * (vecMulVec v w)ᵀ = (1 - d ^ 2) • vecMulVec v v := by
    rw [transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, hwG, dotProduct_comm, hL4c,
      vecMulVec_smul]
  have hA' : A * G * Aᵀ = A₂ * G * A₂ᵀ - A₂ * G * (vecMulVec v w)ᵀ - vecMulVec v w * G * A₂ᵀ +
      vecMulVec v w * G * (vecMulVec v w)ᵀ := by
    rw [hA, transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hG0 : A₂ * G * A₂ᵀ = G - vecMulVec g g := by rw [← hS0]; abel
  rw [hA', hG0, h1, h1', h2]
  simp only [vecMulVec_add, add_vecMulVec, smul_vecMulVec, vecMulVec_smul]
  module

end Matrix



open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hypotheses of the factorisation: the book's, without invertibility of `P` and `1 + P Q`. -/
private theorem exists_factor_core {A : Matrix ι ι ℝ} {v w : ι → ℝ} {P Q R : Matrix ι ι ℝ}
    (hAA : A.NonResonant) (hCC : (A + vecMulVec v w).NonResonant)
    (hAC : ∀ a ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)),
      ∀ b ∈ spectrum ℂ ((A + vecMulVec v w).map (algebraMap ℝ ℂ)), a * b ≠ 1)
    (hP : P = A * P * Aᵀ + vecMulVec v v)
    (hR : R = A * R * (A + vecMulVec v w) + vecMulVec v w)
    (hQ : Q = (A + vecMulVec v w)ᵀ * Q * (A + vecMulVec v w) + vecMulVec w w)
    (hQu : IsUnit Q.det) :
    ∃ B, R * Q⁻¹ * Rᵀ = B * Q⁻¹ * Bᵀ ∧ B * Q⁻¹ * Bᵀ = P - B * P * Bᵀ := by
  set A₂ := A + vecMulVec v w with hA₂
  -- symmetry of Q
  have hQs : Qᵀ = Q := by
    have h0 : Q - Qᵀ = A₂ᵀ * (Q - Qᵀ) * A₂ := by
      have : Qᵀ = A₂ᵀ * Qᵀ * A₂ + vecMulVec w w := by
        have := congrArg transpose hQ
        simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_vecMulVec,
          Matrix.mul_assoc] using this
      have e : Q - Qᵀ = (A₂ᵀ * Q * A₂ + vecMulVec w w) - (A₂ᵀ * Qᵀ * A₂ + vecMulVec w w) := by
        rw [← hQ, ← this]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      conv_lhs => rw [e]
      abel
    refine (sub_eq_zero.1 (eq_zero_of_eq_mul_mul ?_ h0)).symm
    intro a ha b hb
    rw [Matrix.transpose_map, Matrix.spectrum_transpose] at ha
    exact hCC a ha b hb
  set G := Q⁻¹ with hGdef
  have hG : Q * G = 1 := Matrix.mul_nonsing_inv _ hQu
  have hGs : Gᵀ = G := inverse_transpose hQs hG
  have hA : A = A₂ - vecMulVec v w := by rw [hA₂]; abel
  have hS0 := stein_inverse hQ hQs hG
  have hL4b := mulVec_inverse_weight hQ hQs hG
  have hL4c := dotProduct_inverse_weight hQ hQs hG
  have hS1 := stein_hat hA hS0 hL4b hL4c hGs
  have hD := adjCoeff_dual hQ hQs hG
  set g := G *ᵥ ((adjugate A₂)ᵀ *ᵥ w) with hg
  set d := A₂.det with hd
  set ε : ℝ := (-1) ^ Fintype.card ι with hε
  have hε2 : ε * ε = 1 := by rw [hε, ← pow_add, ← two_mul, pow_mul]; simp
  -- the polynomial factors
  have hqu : IsUnit (aeval A A₂.charpoly.reverse) := isUnit_aeval_reverse_charpoly_real hAC
  set Qa := aeval A A₂.charpoly.reverse with hQa
  set Pa := aeval A A₂.charpoly with hPa
  have hQdet : IsUnit Qa.det := (isUnit_iff_isUnit_det _).1 hqu
  have hQi : Qa * Qa⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQdet
  have hiQ : Qa⁻¹ * Qa = 1 := Matrix.nonsing_inv_mul _ hQdet
  have hQA : Qa * A = A * Qa := by
    have := congrArg (aeval A) (mul_comm A₂.charpoly.reverse X)
    simpa [map_mul] using this
  have hPA : Pa * A = A * Pa := by
    have := congrArg (aeval A) (mul_comm A₂.charpoly X)
    simpa [map_mul] using this
  have hAQi : A * Qa⁻¹ = Qa⁻¹ * A := by
    calc A * Qa⁻¹ = Qa⁻¹ * (Qa * A) * Qa⁻¹ := by
          rw [← Matrix.mul_assoc, hiQ, Matrix.one_mul]
      _ = Qa⁻¹ * (A * Qa) * Qa⁻¹ := by rw [hQA]
      _ = Qa⁻¹ * A := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hQi, Matrix.mul_one]
  set B := Qa⁻¹ * Pa with hB
  have hAB : A * B = B * A := by
    rw [hB, ← Matrix.mul_assoc, hAQi, Matrix.mul_assoc, ← hPA, Matrix.mul_assoc]
  -- the first row identity, by uniqueness
  have hR2 : Qa * R = ∑ k ∈ Finset.range (Fintype.card ι),
      A ^ k * vecMulVec v (w ᵥ* adjCoeff A₂ (Fintype.card ι - 1 - k)) := by
    have hX := stein_sum_adjCoeff A A₂ v w
    set X := ∑ k ∈ Finset.range (Fintype.card ι),
      A ^ k * vecMulVec v (w ᵥ* adjCoeff A₂ (Fintype.card ι - 1 - k)) with hXdef
    have hRQ : Qa * R - A * (Qa * R) * A₂ = Qa * vecMulVec v w := by
      have : A * (Qa * R) * A₂ = Qa * (A * R * A₂) := by
        rw [← Matrix.mul_assoc A, ← hQA]; simp only [Matrix.mul_assoc]
      rw [this, ← Matrix.mul_sub]
      congr 1
      rw [sub_eq_iff_eq_add']; exact hR
    have hDz : X - Qa * R = A * (X - Qa * R) * A₂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : X - A * X * A₂ = Qa * vecMulVec v w := hX
      exact sub_eq_sub_iff_sub_eq_sub.1 (h1.trans hRQ.symm)
    exact (sub_eq_zero.1 (eq_zero_of_eq_mul_mul hAC hDz)).symm
  have hKey := aeval_reverse_mulVec_stein (A := A) (M := A₂) (R := R) (v := v) (w := w) (g := g)
    hD hR2
  have hKn : A *ᵥ (R *ᵥ g) = d • v - ε • (B *ᵥ v) := by
    have h1 : A *ᵥ (R *ᵥ g) = Qa⁻¹ *ᵥ (Qa *ᵥ (A *ᵥ (R *ᵥ g))) := by
      conv_rhs => rw [mulVec_mulVec, hiQ, one_mulVec]
    rw [h1, hKey, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, hiQ, one_mulVec, hB,
      ← mulVec_mulVec]
  have hz : B *ᵥ (d • v + g) = ε • v := by
    have h1 := aeval_charpoly_mulVec_hat (A := A) (M := A₂) (v := v) (w := w) (g := g) hA₂ hD
    rw [hB, ← mulVec_mulVec, h1, mulVec_smul, mulVec_mulVec, hiQ, one_mulVec]
  have hInj : ∀ X Y : Matrix ι ι ℝ, X - A * X * Aᵀ = Y - A * Y * Aᵀ → X = Y :=
    fun X Y h => hAA.stein_injective h
  have hb := factor_b hε2 hAB hz hS1 hP hInj
  have hc := factor_c1 hε2 hR hS0 hL4b hL4c hGs hKn hAB hP hInj
  exact ⟨B, hc.trans hb.symm, hb⟩

end Matrix



open Matrix

namespace Matrix

variable {n : ℕ}

/-- For a one-column matrix, `V * Wᵀ` is the outer product of the columns. -/
private theorem mul_transpose_fin_one {ι : Type*} (V W : Matrix ι (Fin 1) ℝ) :
    V * Wᵀ = vecMulVec (fun i => V i 0) (fun i => W i 0) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply]

/-- The factorisation behind the conjecture for one input. Under the book's hypotheses, minus
invertibility of `P` and of `1 + P Q`, there is a matrix `B` with `R Q⁻¹ Rᵀ = B Q⁻¹ Bᵀ` and
`B Q⁻¹ Bᵀ = P - B P Bᵀ`. Only the invertibility of `Q` is needed, to form `Q⁻¹`. -/
theorem exists_factor_of_nonResonant {A : Matrix (Fin n) (Fin n) ℝ}
    {V W : Matrix (Fin n) (Fin 1) ℝ} {P Q R : Matrix (Fin n) (Fin n) ℝ}
    (hN : NonResonant (fromBlocks A 0 0 (A + V * Wᵀ)))
    (hS : IsDeCockDeMoorSolution A V W P Q R) (hQ : IsUnit Q.det) :
    ∃ B, R * Q⁻¹ * Rᵀ = B * Q⁻¹ * Bᵀ ∧ B * Q⁻¹ * Bᵀ = P - B * P * Bᵀ := by
  obtain ⟨hP, hR, hQ'⟩ := hS
  rw [mul_transpose_fin_one V V] at hP
  rw [mul_transpose_fin_one V W] at hR hN
  rw [mul_transpose_fin_one V W, mul_transpose_fin_one W W] at hQ'
  refine exists_factor_core ?_ ?_ ?_ hP hR hQ' hQ
  · intro a ha b hb
    exact hN a ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inl ha)) b
      ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inl hb))
  · intro a ha b hb
    exact hN a ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inr ha)) b
      ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inr hb))
  · intro a ha b hb
    exact hN a ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inl ha)) b
      ((mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inr hb))

/-- Under the book's hypotheses for one input, `1 + P Q` is automatically nonsingular. This is the
reason the hypothesis `IsUnit (1 + P Q).det` of `DeCockDeMoor` is redundant for `m = 1`: from the
factorisation, `B (Q⁻¹ + P) Bᵀ = P` forces `Q⁻¹ + P` to be invertible, and
`1 + P Q = (Q⁻¹ + P) Q`. -/
theorem isUnit_one_add_mul_of_nonResonant {A : Matrix (Fin n) (Fin n) ℝ}
    {V W : Matrix (Fin n) (Fin 1) ℝ} {P Q R : Matrix (Fin n) (Fin n) ℝ}
    (hN : NonResonant (fromBlocks A 0 0 (A + V * Wᵀ)))
    (hS : IsDeCockDeMoorSolution A V W P Q R) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsUnit (1 + P * Q).det := by
  obtain ⟨B, ha, hb⟩ := exists_factor_of_nonResonant hN hS hQ
  have hb' : B * (Q⁻¹ + P) * Bᵀ = P := by
    rw [Matrix.mul_add, Matrix.add_mul, hb]; abel
  have hdet : IsUnit (B.det * (Q⁻¹ + P).det * B.det) := by
    have := congrArg Matrix.det hb'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    rw [this]; exact hP
  rw [IsUnit.mul_iff, IsUnit.mul_iff] at hdet
  have h1 : 1 + P * Q = (Q⁻¹ + P) * Q := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ hQ]
  rw [h1, Matrix.det_mul]
  exact hdet.1.2.mul hQ

/-- The conjecture of De Cock and De Moor for one input, for every real matrix `A`. Kind: known
result formalized; two 2026 preprints report proofs. The entry's interpretation in terms of
principal angles is not formalized. -/
theorem deCockDeMoor_one (n : ℕ) : DeCockDeMoor n 1 := by
  intro A V W P Q R hN hS hP hQ _
  obtain ⟨B, ha, hb⟩ := exists_factor_of_nonResonant hN hS hQ
  exact charpoly_eq_of_factor hP hQ ha hb

end Matrix

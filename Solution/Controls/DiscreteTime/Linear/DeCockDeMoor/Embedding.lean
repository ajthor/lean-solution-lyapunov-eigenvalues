module

public import Mathlib.Basic.Real.Basic
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.MatrixDeterminantLemma
public import Solution.Controls.DiscreteTime.Linear.DeCockDeMoor.AdjCoeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# The lossless embedding behind the De Cock–De Moor identities

Let `Q = A₂ᵀ Q A₂ + w wᵀ` with `Q` symmetric and invertible, `G = Q⁻¹`, `d = det A₂` and
`c = adj(A₂)ᵀ w`. The bordered matrix `Ṽ = [[A₂, -G c], [wᵀ, d]]` satisfies
`Ṽᵀ diag(Q, 1) Ṽ = diag(Q, 1)`, even when `A₂` is singular. Consequently
`Ṽ diag(G, 1) Ṽᵀ = diag(G, 1)`, which gives the inverse Stein equation without inverting `A₂`.

## Main results

* `Matrix.stein_inverse`: `G - A₂ G A₂ᵀ = (G c)(G c)ᵀ`.
* `Matrix.mulVec_inverse_weight`: `A₂ G w = d G c`.
* `Matrix.dotProduct_inverse_weight`: `wᵀ G w = 1 - d²`.
* `Matrix.adjCoeff_dual`: the coefficient form of the dual determinant identity.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bordered matrix `Ṽ = [[A₂, -g], [wᵀ, det A₂]]`. -/
private def embedding (A₂ : Matrix ι ι ℝ) (w g : ι → ℝ) : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ :=
  fromBlocks A₂ (replicateCol (Fin 1) (-g)) (replicateRow (Fin 1) w) (of fun _ _ => A₂.det)

/-- The weight `diag(Q, 1)`. -/
private def embeddingWeight (Q : Matrix ι ι ℝ) : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ :=
  fromBlocks Q 0 0 1

/-- The Gram identity `Ṽᵀ diag(Q, 1) Ṽ = diag(Q, μ)`, with `μ = d² + cᵀ G c`. -/
private theorem embedding_gram {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) :
    (embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)))ᵀ * embeddingWeight Q *
        embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) =
      fromBlocks Q 0 0 (of fun _ _ =>
        A₂.det ^ 2 + ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w))) := by
  unfold embedding embeddingWeight
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    transpose_replicateRow, transpose_replicateCol]
  have hc : A₂ᵀ *ᵥ ((adjugate A₂)ᵀ *ᵥ w) = A₂.det • w := by
    rw [mulVec_mulVec, ← transpose_mul, adjugate_mul]
    simp [smul_mulVec]
  have hx : ∀ y : ι → ℝ, Q *ᵥ (G *ᵥ y) = y := fun y => by
    rw [mulVec_mulVec, hG, one_mulVec]
  have h2 : A₂ᵀ * Q * replicateCol (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w)) +
      replicateCol (Fin 1) w * (of fun _ _ => A₂.det) = 0 := by
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, ← replicateCol_mulVec, mulVec_neg, hx, mulVec_neg,
      hc]
    ext i j
    simp [Matrix.mul_apply]
    ring
  rw [fromBlocks_inj]
  refine ⟨?_, h2, ?_, ?_⟩
  · have : replicateCol (Fin 1) w * replicateRow (Fin 1) w = vecMulVec w w := by
      ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
    rw [this, ← hQ]
  · have := congrArg transpose h2
    simpa [transpose_mul, hQs, Matrix.mul_assoc] using this
  · have e1 : replicateRow (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w)) *
        (Q * replicateCol (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w))) =
        of fun _ _ => ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) := by
      rw [← replicateCol_mulVec, mulVec_neg, hx, replicateRow_mul_replicateCol, neg_dotProduct,
        dotProduct_neg, neg_neg, dotProduct_comm]
    have e2 : (of fun (_ _ : Fin 1) => A₂.det)ᵀ * (of fun (_ _ : Fin 1) => A₂.det) =
        of fun _ _ => A₂.det ^ 2 := by
      ext i j; simp [Matrix.mul_apply, sq]
    rw [Matrix.mul_assoc, e1, e2]
    ext i j
    simp [add_comm]

/-- If `[A₂; wᵀ]` is injective then some bordering of it by a column is nonsingular. -/
private theorem exists_det_fromBlocks_ne_zero {A₂ : Matrix ι ι ℝ} {w : ι → ℝ}
    (hinj : ∀ x, A₂ *ᵥ x = 0 → w ⬝ᵥ x = 0 → x = 0) :
    ∃ (e : ι → ℝ) (s : ℝ), (fromBlocks A₂ (replicateCol (Fin 1) e) (replicateRow (Fin 1) w)
      (of fun _ _ => s)).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set F : Matrix (ι ⊕ Fin 1) ι ℝ := fromRows A₂ (replicateRow (Fin 1) w) with hF
  have hFx : ∀ x, F *ᵥ x = Sum.elim (A₂ *ᵥ x) (fun _ => w ⬝ᵥ x) := fun x => by
    rw [hF, fromRows_mulVec]
    congr 1
  have hinj' : Function.Injective (Matrix.mulVecLin F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply, hFx] at hx
    exact hinj x (funext fun i => by simpa using congrFun hx (Sum.inl i))
      (by simpa using congrFun hx (Sum.inr 0))
  have hrange : LinearMap.range (Matrix.mulVecLin F) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2
      (hcon (fun i => u (Sum.inl i)) (u (Sum.inr 0)))
    set x : ι → ℝ := fun i => v (Sum.inl i) with hx
    set t : ℝ := v (Sum.inr 0) with ht
    have hvv : v = Sum.elim x (fun _ => t) := by
      funext j
      rcases j with j | j
      · rfl
      · simp [ht, Fin.fin_one_eq_zero j]
    rw [hvv, fromBlocks_mulVec] at hv
    have h1 : A₂ *ᵥ x + t • (fun i => u (Sum.inl i)) = 0 := by
      have hce : (replicateCol (Fin 1) fun i => u (Sum.inl i)) *ᵥ (fun _ : Fin 1 => t) =
          t • fun i => u (Sum.inl i) := by
        ext i; simp [mulVec, dotProduct, mul_comm]
      simpa [hce] using congrArg (fun f => f ∘ Sum.inl) hv
    have h2 : w ⬝ᵥ x + u (Sum.inr 0) * t = 0 := by
      simpa [dotProduct, Matrix.mulVec] using congrFun hv (Sum.inr 0)
    by_cases ht0 : t = 0
    · exfalso
      apply hv0
      rw [hvv, ht0]
      have hx0 : x = 0 := hinj x (by simpa [ht0] using h1) (by simpa [ht0] using h2)
      rw [hx0]
      funext j; rcases j with j | j <;> simp
    · refine ⟨-(t⁻¹) • x, ?_⟩
      rw [Matrix.mulVecLin_apply, hFx]
      funext j
      rcases j with j | j
      · have := congrFun h1 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simp only [Sum.elim_inl, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        field_simp
        linarith
      · obtain rfl := Fin.fin_one_eq_zero j
        simp only [Sum.elim_inr, dotProduct_smul, smul_eq_mul]
        field_simp
        linarith
  have := LinearMap.finrank_range_of_inj hinj'
  rw [hrange, finrank_top] at this
  simp at this


/-- The bordered determinant of `embedding`. -/
private theorem det_embedding (A₂ : Matrix ι ι ℝ) (w g : ι → ℝ) :
    (embedding A₂ w g).det = A₂.det ^ 2 + ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ g := by
  unfold embedding
  rw [det_fromBlocks_replicateCol_replicateRow, mulVec_neg, dotProduct_neg, mulVec_transpose,
    ← dotProduct_mulVec, sq]
  ring


/-- The scalar `μ = d² + cᵀ G c` is not zero. -/
private theorem embedding_mu_ne_zero {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) :
    A₂.det ^ 2 + ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) ≠ 0 := by
  intro hμ
  have hGQ : G * Q = 1 := mul_eq_one_comm.1 hG
  set c := (adjugate A₂)ᵀ *ᵥ w with hc
  set Vt := embedding A₂ w (G *ᵥ c) with hVt
  have hdet : Vt.det = 0 := by rw [hVt, det_embedding]; exact hμ
  have hgram := embedding_gram hQ hQs hG
  rw [← hc, hμ, ← hVt] at hgram
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  set y : ι → ℝ := fun i => v (Sum.inl i) with hy
  set η : ℝ := v (Sum.inr 0) with hη
  have hvv : v = Sum.elim y (fun _ => η) := by
    funext j
    rcases j with j | j
    · rfl
    · simp [hη, Fin.fin_one_eq_zero j]
  have hgv : (fromBlocks Q 0 0 (of fun (_ _ : Fin 1) => (0 : ℝ))) *ᵥ v = 0 := by
    rw [← hgram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
    simp
  rw [hvv, fromBlocks_mulVec] at hgv
  have hQy : Q *ᵥ y = 0 := by
    simpa using congrArg (fun f => f ∘ Sum.inl) hgv
  have hy0 : y = 0 := by
    have := congrArg (fun z => G *ᵥ z) hQy
    simpa [mulVec_mulVec, hGQ] using this
  have hη0 : η ≠ 0 := by
    intro h
    apply hv0
    rw [hvv, hy0, h]
    funext j; rcases j with j | j <;> simp
  rw [hvv, hy0] at hv
  have hv' := hv
  rw [hVt, embedding, fromBlocks_mulVec] at hv'
  have hg : G *ᵥ c = 0 := by
    funext i
    have h1 := congrFun hv' (Sum.inl i)
    simp [mulVec, dotProduct] at h1
    rcases h1 with h1 | h1
    · simpa [mulVec, dotProduct] using h1
    · exact absurd h1 hη0
  have hc0 : c = 0 := by
    have := congrArg (fun z => Q *ᵥ z) hg
    simpa [mulVec_mulVec, hG] using this
  have hd0 : A₂.det = 0 := by
    have h1 := congrFun hv' (Sum.inr 0)
    simp [mulVec, dotProduct] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 hη0
  have hinj : ∀ x, A₂ *ᵥ x = 0 → w ⬝ᵥ x = 0 → x = 0 := by
    intro x h1 h2
    have hQx : Q *ᵥ x = 0 := by
      have : Q *ᵥ x = (A₂ᵀ * Q * A₂ + vecMulVec w w) *ᵥ x := by rw [← hQ]
      rw [this, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, vecMulVec_mulVec, h2]
      simp
    have := congrArg (fun z => G *ᵥ z) hQx
    simpa [mulVec_mulVec, hGQ] using this
  obtain ⟨e, s, hne⟩ := exists_det_fromBlocks_ne_zero hinj
  apply hne
  rw [det_fromBlocks_replicateCol_replicateRow, hd0, dotProduct_mulVec, ← mulVec_transpose, ← hc,
    hc0]
  simp


/-- The scalar `μ = d² + cᵀ G c` equals one. -/
private theorem embedding_mu_eq_one {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) :
    A₂.det ^ 2 + ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) = 1 := by
  set μ := A₂.det ^ 2 + ((adjugate A₂)ᵀ *ᵥ w) ⬝ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) with hμ
  have hdetQ : Q.det ≠ 0 := by
    intro h
    have := congrArg det hG
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hdet : (embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w))).det = μ := by
    rw [det_embedding, hμ, dotProduct_comm]
  have hgram := congrArg det (embedding_gram hQ hQs hG)
  rw [← hμ, det_mul, det_mul, det_transpose, hdet, embeddingWeight, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁] at hgram
  simp at hgram
  rcases hgram with h | h
  · have : (μ - 1) * Q.det = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hdetQ
  · exact absurd h (embedding_mu_ne_zero hQ hQs hG)


/-- The dual Gram identity `Ṽ diag(G, 1) Ṽᵀ = diag(G, 1)`. -/
private theorem embedding_mul_inv {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) :
    embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) * fromBlocks G 0 0 1 *
      (embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)))ᵀ = fromBlocks G 0 0 1 := by
  have hGQ : G * Q = 1 := mul_eq_one_comm.1 hG
  set Vt := embedding A₂ w (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) with hVt
  have hgram : Vtᵀ * embeddingWeight Q * Vt = embeddingWeight Q := by
    rw [hVt, embedding_gram hQ hQs hG, embedding_mu_eq_one hQ hQs hG, embeddingWeight]
    congr 1
    ext i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    simp
  have hD1 : embeddingWeight Q * fromBlocks G 0 0 1 = 1 := by
    rw [embeddingWeight, fromBlocks_multiply, hG]
    simp [fromBlocks_one]
  have hD2 : fromBlocks G 0 0 1 * embeddingWeight Q = 1 := by
    rw [embeddingWeight, fromBlocks_multiply, hGQ]
    simp [fromBlocks_one]
  have h1 : (fromBlocks G 0 0 1 * Vtᵀ * embeddingWeight Q) * Vt = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Vtᵀ, hgram, hD2]
  have h2 := mul_eq_one_comm.1 h1
  calc Vt * fromBlocks G 0 0 1 * Vtᵀ
      = (Vt * (fromBlocks G 0 0 1 * Vtᵀ * embeddingWeight Q)) * fromBlocks G 0 0 1 := by
        rw [Matrix.mul_assoc Vt, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hD1]
        simp
    _ = fromBlocks G 0 0 1 := by rw [h2, Matrix.one_mul]


section Blocks

variable {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}

/-- The inverse Stein equation: `G - A₂ G A₂ᵀ = (G c)(G c)ᵀ`, where `G = Q⁻¹` and
`c = adj(A₂)ᵀ w`. -/
theorem stein_inverse (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) :
    G - A₂ * G * A₂ᵀ = vecMulVec (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) := by
  have h := embedding_mul_inv hQ hQs hG
  unfold embedding at h
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, transpose_replicateRow,
    transpose_replicateCol, Matrix.mul_assoc] at h
  obtain ⟨h1, -, -, -⟩ := h
  have hv : replicateCol (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w)) *
      replicateRow (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w)) =
      vecMulVec (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) := by
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
  rw [hv] at h1
  rw [Matrix.mul_assoc]
  exact sub_eq_iff_eq_add'.2 h1.symm

/-- `A₂ G w = det A₂ • G c`. -/
theorem mulVec_inverse_weight (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q)
    (hG : Q * G = 1) :
    A₂ *ᵥ (G *ᵥ w) = A₂.det • (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) := by
  have h := embedding_mul_inv hQ hQs hG
  unfold embedding at h
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, transpose_replicateRow,
    transpose_replicateCol, Matrix.mul_assoc] at h
  obtain ⟨-, h2, -, -⟩ := h
  rw [← replicateCol_mulVec, ← replicateCol_mulVec] at h2
  have hv : replicateCol (Fin 1) (-(G *ᵥ (adjugate A₂)ᵀ *ᵥ w)) * (of fun (_ _ : Fin 1) => A₂.det)ᵀ =
      replicateCol (Fin 1) (-(A₂.det • (G *ᵥ (adjugate A₂)ᵀ *ᵥ w))) := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [hv] at h2
  funext i
  have := congrFun (congrFun h2 i) 0
  simp only [Matrix.add_apply, replicateCol_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at this
  rw [Pi.smul_apply, smul_eq_mul]
  linarith

/-- `wᵀ G w = 1 - (det A₂)²`. -/
theorem dotProduct_inverse_weight (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q)
    (hG : Q * G = 1) : w ⬝ᵥ (G *ᵥ w) = 1 - A₂.det ^ 2 := by
  have h := embedding_mul_inv hQ hQs hG
  unfold embedding at h
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, transpose_replicateRow,
    transpose_replicateCol, Matrix.mul_assoc] at h
  obtain ⟨-, -, -, h4⟩ := h
  rw [← replicateCol_mulVec, replicateRow_mul_replicateCol] at h4
  have := congrFun (congrFun h4 0) 0
  simp [Matrix.mul_apply] at this
  linarith

end Blocks

/-! ### The dual determinant identity

For `Q = A₂ᵀ Q A₂ + w wᵀ` with `Q` symmetric and invertible, `G = Q⁻¹`, `d = det A₂` and
`c = adj(A₂)ᵀ w`, comparing coefficients of the bordered determinant of
`[[z - A₂ᵀ, w], [(G c)ᵀ, d]]`
gives `wᵀ adjCoeff A₂ j (G c) = d p_j - (-1)ⁿ q_j`. -/

section D2

variable {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}

/-- The inverse of the symmetric matrix `Q` is symmetric. -/
theorem inverse_transpose (hQs : Qᵀ = Q) (hG : Q * G = 1) : Gᵀ = G := by
  have hGQ : G * Q = 1 := mul_eq_one_comm.1 hG
  calc Gᵀ = Gᵀ * (Q * G) := by rw [hG, Matrix.mul_one]
    _ = (Gᵀ * Q) * G := by rw [Matrix.mul_assoc]
    _ = G := by
      have : Gᵀ * Q = 1 := by
        have := congrArg transpose hG
        rwa [transpose_mul, hQs, transpose_one] at this
      rw [this, Matrix.one_mul]

/-- The key determinant identity at a real point `z`. -/
theorem det_dual (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1)
    (z : ℝ) :
    A₂.det * (z • (1 : Matrix ι ι ℝ) - A₂ᵀ).det -
      (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w)) ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) - A₂ᵀ).adjugate *ᵥ w) =
      (z • A₂ - 1).det := by
  have hGs := inverse_transpose hQs hG
  have hS0 := stein_inverse hQ hQs hG
  have hL4b := mulVec_inverse_weight hQ hQs hG
  have hL4c := dotProduct_inverse_weight hQ hQs hG
  set c := (adjugate A₂)ᵀ *ᵥ w with hc
  set g := G *ᵥ c with hg
  have hN : embeddingWeight Q * embedding A₂ w g * fromBlocks G 0 0 1 *
      fromBlocks (z • (1 : Matrix ι ι ℝ) - A₂ᵀ) (replicateCol (Fin 1) w) (replicateRow (Fin 1) g)
        (of fun _ _ => A₂.det) =
      fromBlocks (z • (Q * A₂ * G) - 1) 0 (replicateRow (Fin 1) (z • (w ᵥ* G))) 1 := by
    unfold embeddingWeight embedding
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    have hcr : replicateCol (Fin 1) g * replicateRow (Fin 1) g = vecMulVec g g := by
      ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
    have hneg : replicateCol (Fin 1) (-g) = -replicateCol (Fin 1) g := by ext; simp
    have hkey : A₂ * (G * A₂ᵀ) + vecMulVec g g = G := by
      rw [← Matrix.mul_assoc, ← hS0]; abel
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h' : Q * (A₂ * (G * A₂ᵀ)) + Q * vecMulVec g g = 1 := by
        rw [← Matrix.mul_add, hkey, hG]
      have h'' : Q * (A₂ * (G * A₂ᵀ)) = 1 - Q * vecMulVec g g := eq_sub_of_add_eq h'
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hneg, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
      rw [hcr, h'']
      abel
    · have hQg : Q *ᵥ g = c := by rw [hg, mulVec_mulVec, hG, one_mulVec]
      have e1 : Q * A₂ * G * replicateCol (Fin 1) w = replicateCol (Fin 1) (A₂.det • c) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← replicateCol_mulVec, ← replicateCol_mulVec,
          ← replicateCol_mulVec, hL4b, mulVec_smul, hQg]
      have e2 : Q * replicateCol (Fin 1) (-g) * (of fun (_ _ : Fin 1) => A₂.det) =
          replicateCol (Fin 1) (-(A₂.det • c)) := by
        rw [← replicateCol_mulVec, mulVec_neg, hQg]
        ext i j; simp [Matrix.mul_apply, mul_comm]
      rw [e1, e2]
      ext i j; simp
    · have hwG : w ᵥ* G = G *ᵥ w := by rw [← mulVec_transpose, hGs]
      have e1 : replicateRow (Fin 1) w * G * (z • (1 : Matrix ι ι ℝ) - A₂ᵀ) =
          replicateRow (Fin 1) (z • (w ᵥ* G) - A₂.det • g) := by
        rw [← replicateRow_vecMul, ← replicateRow_vecMul]
        congr 1
        rw [vecMul_sub, vecMul_smul, vecMul_one, vecMul_transpose, hwG, hL4b]
      rw [e1]
      ext i j; simp [Matrix.mul_apply]
    · have e1 : replicateRow (Fin 1) w * G * replicateCol (Fin 1) w =
          of fun _ _ => w ⬝ᵥ (G *ᵥ w) := by
        rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol]
      rw [e1, hL4c]
      ext i j
      obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      simp [Matrix.mul_apply]; ring
  have hdetVt : (embedding A₂ w g).det = 1 := by
    rw [det_embedding]; exact embedding_mu_eq_one hQ hQs hG
  have hQG : Q.det * G.det = 1 := by rw [← det_mul, hG, det_one]
  have hdetQ : Q.det ≠ 0 := left_ne_zero_of_mul_eq_one hQG
  have hT : z • (Q * A₂ * G) - 1 = Q * (z • A₂ - 1) * G := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hG]
  have hdet := congrArg det hN
  rw [det_mul, det_mul, det_mul, hdetVt, embeddingWeight, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, det_fromBlocks_replicateCol_replicateRow, det_fromBlocks_zero₁₂, hT,
    det_mul, det_mul] at hdet
  simp only [det_one, mul_one] at hdet
  have : (z • A₂ - 1).det = A₂.det * (z • (1 : Matrix ι ι ℝ) - A₂ᵀ).det -
      g ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) - A₂ᵀ).adjugate *ᵥ w) := by
    have h2 : Q.det * G.det * (A₂.det * (z • (1 : Matrix ι ι ℝ) - A₂ᵀ).det -
        g ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) - A₂ᵀ).adjugate *ᵥ w)) =
        Q.det * (z • A₂ - 1).det * G.det := by linear_combination hdet
    rw [hQG, one_mul] at h2
    rw [h2]
    have : Q.det * (z • A₂ - 1).det * G.det = (Q.det * G.det) * (z • A₂ - 1).det := by ring
    rw [this, hQG, one_mul]
  exact this.symm

end D2

open Polynomial

private theorem eval_charmatrix_map (M : Matrix ι ι ℝ) (z : ℝ) :
    (charmatrix M).map (eval z) = z • (1 : Matrix ι ι ℝ) - M := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem eval_charpolyRev' (M : Matrix ι ι ℝ) (z : ℝ) :
    eval z M.charpolyRev = (1 - z • M).det := by
  rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]; ring

/-- The coefficients of the dual identity: `wᵀ C_j G c = det A₂ * p_j - (-1)ⁿ * q_j`, where `p` is
the characteristic polynomial of `A₂` and `q` its reverse. -/
theorem adjCoeff_dual {A₂ Q G : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : Q = A₂ᵀ * Q * A₂ + vecMulVec w w) (hQs : Qᵀ = Q) (hG : Q * G = 1) (j : ℕ) :
    w ⬝ᵥ (adjCoeff A₂ j *ᵥ (G *ᵥ ((adjugate A₂)ᵀ *ᵥ w))) =
      A₂.det * A₂.charpoly.coeff j -
        (-1) ^ Fintype.card ι * A₂.charpoly.reverse.coeff j := by
  set g := G *ᵥ ((adjugate A₂)ᵀ *ᵥ w) with hg
  set ψ : ℝ[X] := ∑ a, ∑ b, C (w a * g b) * (charmatrix A₂).adjugate a b with hψ
  have hcoeff : ψ.coeff j = w ⬝ᵥ (adjCoeff A₂ j *ᵥ g) := by
    simp only [hψ, finsetSum_coeff, coeff_C_mul, matPolyEquiv_coeff_apply, dotProduct, mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hpoly : ψ = C A₂.det * A₂.charpoly - C ((-1) ^ Fintype.card ι) * A₂.charpoly.reverse := by
    refine Polynomial.funext fun z => ?_
    have h1 : eval z ψ = w ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) - A₂).adjugate *ᵥ g) := by
      have hm : ((charmatrix A₂).map (eval z)).adjugate =
          (charmatrix A₂).adjugate.map (eval z) :=
        (RingHom.map_adjugate (evalRingHom z) (charmatrix A₂)).symm
      rw [← eval_charmatrix_map, hm]
      simp only [hψ, eval_finsetSum, eval_mul, eval_C, dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.map_apply]
      ring
    have h2 := det_dual hQ hQs hG z
    rw [← hg] at h2
    have e1 : (z • (1 : Matrix ι ι ℝ) - A₂ᵀ) = (z • (1 : Matrix ι ι ℝ) - A₂)ᵀ := by
      simp [transpose_sub, transpose_smul]
    have e2 : (z • A₂ - 1 : Matrix ι ι ℝ) = -(1 - z • A₂) := by abel
    rw [e1, det_transpose, ← adjugate_transpose, e2, det_neg] at h2
    have e3 : g ⬝ᵥ (((z • (1 : Matrix ι ι ℝ) - A₂).adjugate)ᵀ *ᵥ w) =
        w ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) - A₂).adjugate *ᵥ g) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [e3] at h2
    rw [h1, eval_sub, eval_mul, eval_mul, eval_C, eval_C, reverse_charpoly, eval_charpoly,
      eval_charpolyRev']
    simp only [Matrix.scalar_apply, ← smul_one_eq_diagonal]
    linarith
  rw [← hcoeff, hpoly, coeff_sub, coeff_C_mul, coeff_C_mul]



end Matrix

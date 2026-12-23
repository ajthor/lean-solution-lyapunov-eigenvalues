module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# The matrix determinant lemma without invertibility, and the bordered determinant

For a square matrix `A` over a commutative ring and vectors `u`, `v`,
`det (A + u vᵀ) = det A + vᵀ adj(A) u`. From it follows the bordered determinant formula
`det [[M, b], [rᵀ, δ]] = δ det M - rᵀ adj(M) b`.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

private lemma det_add_vecMulVec_restrict (u v : ι → R) (s : Finset ι) (C : Matrix ι ι R) :
    (C + vecMulVec u (fun j => if j ∈ s then v j else 0)).det =
      C.det + ∑ j ∈ s, v j * (C.updateCol j u).det := by
  induction s using Finset.induction_on generalizing C with
  | empty =>
    have : vecMulVec u (fun _ : ι => (0 : R)) = 0 := by ext; simp [vecMulVec_apply]
    simp [this]
  | insert j s hj ih =>
    have e : C + vecMulVec u (fun i => if i ∈ insert j s then v i else 0) =
        C.updateCol j (fun k => C k j + v j * u k) +
          vecMulVec u (fun i => if i ∈ s then v i else 0) := by
      ext k i
      by_cases hij : i = j
      · subst hij
        simp [vecMulVec_apply, hj, mul_comm]
      · simp [vecMulVec_apply, hij]
    have hC' : (C.updateCol j (fun k => C k j + v j * u k)).det =
        C.det + v j * (C.updateCol j u).det := by
      have : (fun k => C k j + v j * u k) = (fun k => C k j) + v j • u := by
        ext k; simp
      rw [this, det_updateCol_add, det_updateCol_smul]
      simp
    rw [e, ih, hC', Finset.sum_insert hj]
    have : ∑ i ∈ s, v i * ((C.updateCol j (fun k => C k j + v j * u k)).updateCol i u).det =
        ∑ i ∈ s, v i * (C.updateCol i u).det := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have h1 : (C.updateCol j (fun k => C k j + v j * u k)).updateCol i u =
          (C.updateCol i u).updateCol j (fun k => (C.updateCol i u) k j + v j * u k) := by
        rw [updateCol_comm _ hij.symm]
        congr 1
        ext k
        simp [updateCol_ne hij.symm]
      have h2 : (fun k => (C.updateCol i u) k j + v j * u k) =
          (fun k => (C.updateCol i u) k j) + v j • u := by
        ext k; simp
      rw [h1, h2, det_updateCol_add, det_updateCol_smul]
      have h3 : ((C.updateCol i u).updateCol j u).det = 0 :=
        det_zero_of_column_eq hij (by intro k; simp [hij])
      simp [h3]
    rw [this]; ring

/-- The **matrix determinant lemma**, without any invertibility hypothesis: it removes the
`IsUnit` hypothesis of Mathlib's `Matrix.det_add_replicateCol_mul_replicateRow`. -/
theorem det_add_vecMulVec (A : Matrix ι ι R) (u v : ι → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have := det_add_vecMulVec_restrict u v Finset.univ A
  simp only [Finset.mem_univ, ite_true] at this
  rw [this, ← cramer_eq_adjugate_mulVec, dotProduct]
  simp [cramer_apply]

/-- The **bordered determinant**: `det [[M, b], [rᵀ, δ]] = δ det M - rᵀ adj(M) b`. -/
theorem det_fromBlocks_replicateCol_replicateRow (M : Matrix ι ι R) (b r : ι → R) (δ : R) :
    (fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) r)
      (Matrix.of fun _ _ => δ)).det = δ * M.det - r ⬝ᵥ (M.adjugate *ᵥ b) := by
  set K0 : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) R :=
    fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) r) 0 with hK0
  have hadj : K0.adjugate (Sum.inr 0) (Sum.inr 0) = M.det := by
    rw [adjugate_apply]
    have : K0.updateRow (Sum.inr 0) (Pi.single (Sum.inr 0) 1) =
        fromBlocks M (replicateCol (Fin 1) b) 0 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        (try obtain rfl := Fin.fin_one_eq_zero i) <;> (try obtain rfl := Fin.fin_one_eq_zero j) <;>
        simp [hK0, updateRow_apply]
    rw [this, det_fromBlocks_zero₂₁]
    simp
  have key : ∀ δ : R, (fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) r)
      (Matrix.of fun _ _ => δ)).det = K0.det + δ * M.det := by
    intro δ
    have e : fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) r)
        (Matrix.of fun _ _ => δ) =
        K0 + vecMulVec (Sum.elim (fun _ => 0) (fun _ => δ))
          (Sum.elim (fun _ => 0) (fun _ => 1)) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        (try obtain rfl := Fin.fin_one_eq_zero i) <;> (try obtain rfl := Fin.fin_one_eq_zero j) <;>
        simp [hK0, vecMulVec_apply]
    rw [e, det_add_vecMulVec]
    have : (Sum.elim (fun _ => (0 : R)) (fun _ => (1 : R)) : ι ⊕ Fin 1 → R) ⬝ᵥ
        (K0.adjugate *ᵥ Sum.elim (fun _ => (0 : R)) (fun _ => δ)) = δ * M.det := by
      rw [← hadj]
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
      ring
    rw [this]
  have h1 := key 1
  have h2 : (fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) r)
      (Matrix.of fun _ _ => (1 : R))).det = M.det - r ⬝ᵥ (M.adjugate *ᵥ b) := by
    have : (Matrix.of fun _ _ => (1 : R) : Matrix (Fin 1) (Fin 1) R) = 1 := by
      ext i j
      obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      simp
    rw [this, det_fromBlocks_one₂₂]
    have : M - replicateCol (Fin 1) b * replicateRow (Fin 1) r = M + vecMulVec (-b) r := by
      have hn : vecMulVec (-b) r = -vecMulVec b r := by ext; simp [vecMulVec_apply]
      have hbr : replicateCol (Fin 1) b * replicateRow (Fin 1) r = vecMulVec b r := by
        ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
      rw [hbr, hn, sub_eq_add_neg]
    rw [this, det_add_vecMulVec]
    simp [sub_eq_add_neg, mulVec_neg, dotProduct_neg]
  rw [key δ]
  have : K0.det = - (r ⬝ᵥ (M.adjugate *ᵥ b)) := by
    have h3 := h1.symm.trans h2
    linear_combination h3
  rw [this]; ring

end Matrix

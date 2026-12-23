module

public import Solution.Controls.DiscreteTime.Linear.Stein
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.SpectrumFromBlocks
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The Lyapunov equations of De Cock and De Moor

De Cock and De Moor (Problem 9.1 of Blondel and Megretski, *Unsolved Problems in Mathematical
Systems and Control Theory*, 2004) consider, for `A : n × n` and `V, W : n × m`, the Stein
equation for the stacked system
`[P R; Rᵀ Q] = N [P R; Rᵀ Q] Nᵀ + [V; W] [V; W]ᵀ`, with `N = diag (A, (A + V Wᵀ)ᵀ)`.
Written block by block it is three equations, for `P`, for `R` and for `Q`.

## Main definitions

* `Matrix.IsDeCockDeMoorSolution A V W P Q R`: `P, Q, R` solve the three block equations.
* `Matrix.DeCockDeMoor n m`: the statement of the conjecture with `m` inputs.

## Main results

* `Matrix.IsDeCockDeMoorSolution.iff_fromBlocks`: the block equations are the book's equation (1).
* `Matrix.charpoly_eq_of_factor`: the conclusion follows from a factorisation `R Q⁻¹ Rᵀ = B Q⁻¹ Bᵀ
  = P - B P Bᵀ`.
* `Matrix.deCockDeMoor_one`, in `Controls.DiscreteTime.Linear.DeCockDeMoor.Factor`: the proof of
  the conjecture for one input and every `n`.
* `Matrix.deCockDeMoor_one_one`: the case `n = 1`, one input.
* `Matrix.not_deCockDeMoor_two`: the statement is false for two inputs. The book states it for one
  input only.
-/

@[expose] public section

open Matrix Polynomial

namespace Matrix

variable {n m : ℕ}

/-- `P, Q, R` solve the Lyapunov (Stein) equation of De Cock and De Moor,
`[P R; Rᵀ Q] = N [P R; Rᵀ Q] Nᵀ + [V; W] [V; W]ᵀ` with `N = diag (A, (A + V Wᵀ)ᵀ)`, written block
by block:
`P = A P Aᵀ + V Vᵀ`, `R = A R (A + V Wᵀ) + V Wᵀ` and `Q = (A + V Wᵀ)ᵀ Q (A + V Wᵀ) + W Wᵀ`.
The lower-left block equation is the transpose of the one for `R`, so it is omitted. -/
structure IsDeCockDeMoorSolution (A : Matrix (Fin n) (Fin n) ℝ) (V W : Matrix (Fin n) (Fin m) ℝ)
    (P Q R : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The upper-left block: `P = A P Aᵀ + V Vᵀ`. -/
  left : P = A * P * Aᵀ + V * Vᵀ
  /-- The upper-right block: `R = A R (A + V Wᵀ) + V Wᵀ`. -/
  cross : R = A * R * (A + V * Wᵀ) + V * Wᵀ
  /-- The lower-right block: `Q = (A + V Wᵀ)ᵀ Q (A + V Wᵀ) + W Wᵀ`. -/
  right : Q = (A + V * Wᵀ)ᵀ * Q * (A + V * Wᵀ) + W * Wᵀ

/-- A hand-solved instance with `n = m = 1`: for `A = 1/2` and `V = W = 1`, the solution is
`P = 4/3`, `Q = -4/5` and `R = 4`. -/
example : IsDeCockDeMoorSolution (n := 1) (m := 1) !![1 / 2] !![1] !![1] !![4 / 3] !![-4 / 5]
    !![4] := by
  have ht (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![a] := by
    ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [transpose_add, transpose_mul, ht] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [mul_apply, add_apply]

/-- `P = 0` is never part of a solution when `V V ≠ 0`: for `A = 0` and `V = W = 1`, the first
equation forces `P = 1`. -/
example (Q R : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ IsDeCockDeMoorSolution (n := 1) (m := 1) 0 !![1] !![1] 0 Q R := fun h ↦ by
  have := congrFun (congrFun h.left 0) 0
  simp [Function.swap, vecHead] at this


/-- The conjecture of De Cock and De Moor for `m` inputs: if no two eigenvalues of
`diag(A, A + V Wᵀ)` multiply to `1`, the matrices `P Q R` solve the Lyapunov equation (1), and `P`,
`Q` and `1 + P Q` are nonsingular, then `P⁻¹ R Q⁻¹ Rᵀ` and `(1 + P Q)⁻¹` have the same
characteristic polynomial, hence the same eigenvalues with multiplicity. The book states it with
`m = 1` and asks only for equal eigenvalues. -/
def DeCockDeMoor (n m : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (V W : Matrix (Fin n) (Fin m) ℝ)
    (P Q R : Matrix (Fin n) (Fin n) ℝ),
    NonResonant (fromBlocks A 0 0 (A + V * Wᵀ)) → IsDeCockDeMoorSolution A V W P Q R →
    IsUnit P.det → IsUnit Q.det → IsUnit (1 + P * Q).det →
    (P⁻¹ * R * Q⁻¹ * Rᵀ).charpoly = ((1 + P * Q)⁻¹).charpoly

section Spectrum

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The only eigenvalue of a `1 × 1` real matrix is its entry. -/
private theorem mem_spectrum_fin_one_iff (X : Matrix (Fin 1) (Fin 1) ℝ) (a : ℂ) :
    a ∈ spectrum ℂ (X.map (algebraMap ℝ ℂ)) ↔ a = (X 0 0 : ℝ) := by
  simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.algebraMap_matrix_apply, sub_eq_zero]

/-- The eigenvalues of a `2 × 2` real matrix are the roots of its characteristic polynomial. -/
private theorem mem_spectrum_fin_two_iff_entries (X : Matrix (Fin 2) (Fin 2) ℝ) (a : ℂ) :
    a ∈ spectrum ℂ (X.map (algebraMap ℝ ℂ)) ↔
      (a - X 0 0) * (a - X 1 1) - (X 0 1 : ℝ) * (X 1 0 : ℝ) = 0 := by
  simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero,
    Matrix.algebraMap_matrix_apply]

end Spectrum

/-- The input matrix `V = (1 0)` of the two-input counterexample. -/
private def counterV : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- The output matrix `W = (0 1)` of the two-input counterexample. -/
private def counterW : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

private lemma counterV_mul_transpose_self : counterV * counterVᵀ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [counterV, Matrix.mul_apply, Fin.sum_univ_two]

private lemma counterW_mul_transpose_self : counterW * counterWᵀ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [counterW, Matrix.mul_apply, Fin.sum_univ_two]

private lemma counterV_mul_transpose_counterW : counterV * counterWᵀ = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [counterV, counterW, Matrix.mul_apply, Fin.sum_univ_two]

/-- The conjecture fails for two inputs: take `n = 1`, `A = 0`, `V = (1 0)` and `W = (0 1)`. Then
`P = Q = 1` and `R = 0`, and the characteristic polynomials are `X` and `X - 1 / 2`. The book states
the conjecture for vectors `v` and `w`, that is, for one input, so this shows that the extension to
several inputs fails, not that the book's claim fails. -/
theorem not_deCockDeMoor_two : ¬ DeCockDeMoor 1 2 := by
  intro h
  have key := h 0 counterV counterW 1 1 0 ?_ ?_ (by simp) (by simp) (by simp)
  · have := congrArg (Polynomial.eval 0) key
    simp [Matrix.eval_charpoly] at this
  · intro a ha b hb
    simp only [counterV_mul_transpose_counterW, add_zero, fromBlocks_zero] at ha hb
    have h0 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).map (algebraMap ℝ ℂ) = 0 := by
      ext i j
      simp
    rw [h0, spectrum.zero_eq, Set.mem_singleton_iff] at ha hb
    simp [ha, hb]
  · refine ⟨?_, ?_, ?_⟩
    · simp [counterV_mul_transpose_self]
    · simp [counterV_mul_transpose_counterW]
    · simp [counterV_mul_transpose_counterW, counterW_mul_transpose_self]

/-- The scalar identity behind the case `n = 1`: with `c = a + v w`, if `p (1 - a²) = v²`,
`r (1 - a c) = v w` and `q (1 - c²) = w²`, then `r² (1 + p q) = p q`. -/
private lemma scalar_identity {a c v w p q r : ℝ} (hcdef : c = a + v * w) (ha : 1 - a * a ≠ 0)
    (hc : 1 - c * c ≠ 0) (hac : 1 - a * c ≠ 0) (hp : p * (1 - a * a) = v * v)
    (hr : r * (1 - a * c) = v * w) (hq : q * (1 - c * c) = w * w) :
    r * r * (1 + p * q) = p * q := by
  have key : (1 - a * a) * (1 - c * c) + v * v * (w * w) = (1 - a * c) * (1 - a * c) := by
    subst hcdef; ring
  have e1 : r * r * ((1 - a * c) * (1 - a * c)) = v * w * (v * w) := by
    rw [← hr]; ring
  have e2 : p * q * ((1 - a * a) * (1 - c * c)) = v * v * (w * w) := by
    rw [← hp, ← hq]; ring
  have h1 : (r * r * (1 + p * q) - p * q) *
      ((1 - a * a) * (1 - c * c) * ((1 - a * c) * (1 - a * c))) = 0 := by
    linear_combination ((1 - a * a) * (1 - c * c) + v * w * (v * w)) * e1 +
      (r * r * ((1 - a * c) * (1 - a * c)) - (1 - a * c) * (1 - a * c)) * e2 +
      v * w * (v * w) * key
  have h2 : (1 - a * a) * (1 - c * c) * ((1 - a * c) * (1 - a * c)) ≠ 0 := by positivity
  have := (mul_eq_zero.mp h1).resolve_right h2
  linarith

/-- The conjecture holds for `n = 1` and one input, as the book remarks: a direct computation. It is
the `n = 1` instance of `Matrix.deCockDeMoor_one`, kept as an independent check. -/
theorem deCockDeMoor_one_one : DeCockDeMoor 1 1 := by
  intro A V W P Q R hN hS hP hQ hPQ
  obtain ⟨hl, hx, hr⟩ := hS
  have hVW : (A + V * Wᵀ) 0 0 = A 0 0 + V 0 0 * W 0 0 := by
    simp [Matrix.mul_apply]
  have hp : P 0 0 * (1 - A 0 0 * A 0 0) = V 0 0 * V 0 0 := by
    have := congrFun (congrFun hl 0) 0
    simp [Matrix.mul_apply] at this
    linarith
  have hx' : R 0 0 * (1 - A 0 0 * (A 0 0 + V 0 0 * W 0 0)) = V 0 0 * W 0 0 := by
    have := congrFun (congrFun hx 0) 0
    simp [Matrix.mul_apply] at this
    linarith
  have hq : Q 0 0 * (1 - (A 0 0 + V 0 0 * W 0 0) * (A 0 0 + V 0 0 * W 0 0)) =
      W 0 0 * W 0 0 := by
    have := congrFun (congrFun hr 0) 0
    simp [Matrix.mul_apply] at this
    linarith
  have hA := (mem_spectrum_fin_one_iff A _).2 rfl
  have hC := (mem_spectrum_fin_one_iff (A + V * Wᵀ) _).2 rfl
  rw [hVW] at hC
  have hAC : (A 0 0 : ℂ) ∈ spectrum ℂ ((fromBlocks A 0 0 (A + V * Wᵀ)).map (algebraMap ℝ ℂ)) :=
    (mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inl hA)
  have hCC : ((A 0 0 + V 0 0 * W 0 0 : ℝ) : ℂ) ∈
      spectrum ℂ ((fromBlocks A 0 0 (A + V * Wᵀ)).map (algebraMap ℝ ℂ)) :=
    (mem_spectrum_fromBlocks_iff _ _ _).2 (Or.inr (by simpa [hVW] using hC))
  have n1 : 1 - A 0 0 * A 0 0 ≠ 0 := by
    intro h; apply hN _ hAC _ hAC; exact_mod_cast (by linarith : A 0 0 * A 0 0 = 1)
  have n2 : 1 - (A 0 0 + V 0 0 * W 0 0) * (A 0 0 + V 0 0 * W 0 0) ≠ 0 := by
    intro h; apply hN _ hCC _ hCC; exact_mod_cast (by linarith)
  have n3 : 1 - A 0 0 * (A 0 0 + V 0 0 * W 0 0) ≠ 0 := by
    intro h; apply hN _ hAC _ hCC; exact_mod_cast (by linarith)
  have hid := scalar_identity rfl n1 n2 n3 hp hx' hq
  have hP0 : P 0 0 ≠ 0 := by
    rw [Matrix.det_fin_one] at hP; exact (isUnit_iff_ne_zero.1 hP)
  have hQ0 : Q 0 0 ≠ 0 := by
    rw [Matrix.det_fin_one] at hQ; exact (isUnit_iff_ne_zero.1 hQ)
  have hPQ0 : 1 + P 0 0 * Q 0 0 ≠ 0 := by
    have := isUnit_iff_ne_zero.1 hPQ
    rw [Matrix.det_fin_one] at this
    simpa [Matrix.mul_apply] using this
  congr 1
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Ring.inverse_eq_inv', Matrix.diagonal_apply]
  field_simp
  linarith

/-- The blockwise equations are the book's equation (1):
`[P R; Rᵀ Q] = N [P R; Rᵀ Q] Nᵀ + [V; W] [V; W]ᵀ` with `N = diag(A, (A + V Wᵀ)ᵀ)`. Symmetry of `P`
and `Q` is not needed: the `(2, 1)` block of the equation is the transpose of `cross`. -/
theorem IsDeCockDeMoorSolution.iff_fromBlocks (A : Matrix (Fin n) (Fin n) ℝ)
    (V W : Matrix (Fin n) (Fin m) ℝ) (P Q R : Matrix (Fin n) (Fin n) ℝ) :
    IsDeCockDeMoorSolution A V W P Q R ↔
      fromBlocks P R Rᵀ Q =
        fromBlocks A 0 0 (A + V * Wᵀ)ᵀ * fromBlocks P R Rᵀ Q *
            (fromBlocks A 0 0 (A + V * Wᵀ)ᵀ)ᵀ + fromRows V W * (fromRows V W)ᵀ := by
  have hVW : fromRows V W * (fromRows V W)ᵀ = fromBlocks (V * Vᵀ) (V * Wᵀ) (W * Vᵀ) (W * Wᵀ) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  rw [hVW, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
    fromBlocks_inj]
  simp only [zero_mul, add_zero, mul_zero, transpose_zero, zero_add, transpose_transpose]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_, h3⟩
    conv_lhs => rw [h2]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rintro ⟨h1, h2, -, h3⟩
    exact ⟨h1, h2, h3⟩

/-- If `R Q⁻¹ Rᵀ = B Q⁻¹ Bᵀ = P - B P Bᵀ` for some matrix `B`, and `P` and `Q` are nonsingular, then
`P⁻¹ R Q⁻¹ Rᵀ` and `(1 + P Q)⁻¹` have the same characteristic polynomial. Nonsingularity of
`1 + P Q` is not assumed: it follows. -/
theorem charpoly_eq_of_factor {P Q R B : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (ha : R * Q⁻¹ * Rᵀ = B * Q⁻¹ * Bᵀ) (hb : B * Q⁻¹ * Bᵀ = P - B * P * Bᵀ) :
    (P⁻¹ * R * Q⁻¹ * Rᵀ).charpoly = ((1 + P * Q)⁻¹).charpoly := by
  have hb' : B * (Q⁻¹ + P) * Bᵀ = P := by
    rw [Matrix.mul_add, Matrix.add_mul, hb]; abel
  have hdet : IsUnit (B.det * (Q⁻¹ + P).det * B.det) := by
    have := congrArg Matrix.det hb'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    rw [this]; exact hP
  have hB : IsUnit B.det := by
    rw [IsUnit.mul_iff, IsUnit.mul_iff] at hdet; exact hdet.1.1
  obtain ⟨Bi, hBi, hiB⟩ : ∃ Bi, B * Bi = 1 ∧ Bi * B = 1 :=
    ⟨B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hB⟩
  have hQQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQ
  have hQQ' : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  have hCB : (Q⁻¹ + P) * Bᵀ = Bi * P := by
    calc (Q⁻¹ + P) * Bᵀ = (Bi * B) * (Q⁻¹ + P) * Bᵀ := by rw [hiB, Matrix.one_mul]
      _ = Bi * (B * (Q⁻¹ + P) * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = Bi * P := by rw [hb']
  have hinv : (1 + P * Q)⁻¹ = Q⁻¹ * Bᵀ * P⁻¹ * B := by
    apply Matrix.inv_eq_right_inv
    have h1 : 1 + P * Q = (Q⁻¹ + P) * Q := by
      rw [Matrix.add_mul, hQQ]
    calc (1 + P * Q) * (Q⁻¹ * Bᵀ * P⁻¹ * B)
        = (Q⁻¹ + P) * Q * (Q⁻¹ * Bᵀ * P⁻¹ * B) := by rw [h1]
      _ = (Q⁻¹ + P) * (Q * Q⁻¹) * Bᵀ * P⁻¹ * B := by simp only [Matrix.mul_assoc]
      _ = ((Q⁻¹ + P) * Bᵀ) * P⁻¹ * B := by rw [hQQ', Matrix.mul_one]
      _ = 1 := by rw [hCB, Matrix.mul_assoc Bi, hPP, Matrix.mul_one, hiB]
  have e1 : P⁻¹ * R * Q⁻¹ * Rᵀ = P⁻¹ * (R * Q⁻¹ * Rᵀ) := by simp only [Matrix.mul_assoc]
  have e2 : P⁻¹ * (B * Q⁻¹ * Bᵀ) = (P⁻¹ * B) * (Q⁻¹ * Bᵀ) := by simp only [Matrix.mul_assoc]
  have e3 : Q⁻¹ * Bᵀ * P⁻¹ * B = (Q⁻¹ * Bᵀ) * (P⁻¹ * B) := by simp only [Matrix.mul_assoc]
  rw [hinv, e1, ha, e2, e3, Matrix.charpoly_mul_comm]

/-! ### Non-vacuity: the hypotheses are consistent and not always true -/

/-- The eigenvalue `1` of `M = (1)` gives the product `1 · 1 = 1`. -/
example : ¬ NonResonant (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  apply h 1 _ 1 _ (by simp) <;> simp

/-- `diag(1/2, 3/2)` is nonresonant. -/
example : NonResonant (fromBlocks !![(1 / 2 : ℝ)] 0 0 !![(3 / 2 : ℝ)]) := by
  intro a ha b hb
  rw [mem_spectrum_fromBlocks_iff, mem_spectrum_fin_one_iff, mem_spectrum_fin_one_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha hb <;> norm_num

/-- Second instance, `n = 2`, `A` and `A + V Wᵀ` do not commute. -/
example : IsDeCockDeMoorSolution !![(0 : ℝ), 2; 0, 1 / 2] !![(1 : ℝ); 1] !![(1 : ℝ); 1]
    !![(19 / 3 : ℝ), 7 / 3; 7 / 3, 4 / 3] !![(5 / 24 : ℝ), -1 / 4; -1 / 4, -1 / 2]
    !![(-39 / 5 : ℝ), -79 / 5; -6 / 5, -16 / 5] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap, Matrix.vecHead, Matrix.vecTail] <;>
      norm_num

/-- The `n = 2` instance is nonresonant: the eigenvalues of `A` are `0, 1/2` and those of
`A + V Wᵀ` are `3, -1/2`. -/
example : NonResonant (fromBlocks !![(0 : ℝ), 2; 0, 1 / 2]
    0 0 (!![(0 : ℝ), 2; 0, 1 / 2] + !![(1 : ℝ); 1] * (!![(1 : ℝ); 1])ᵀ)) := by
  have key : ∀ a : ℂ, a ∈ spectrum ℂ ((fromBlocks !![(0 : ℝ), 2; 0, 1 / 2]
      0 0 (!![(0 : ℝ), 2; 0, 1 / 2] + !![(1 : ℝ); 1] * (!![(1 : ℝ); 1])ᵀ)).map
        (algebraMap ℝ ℂ)) → a = 0 ∨ a = 1 / 2 ∨ a = 3 ∨ a = -1 / 2 := by
    intro a ha
    rw [mem_spectrum_fromBlocks_iff, mem_spectrum_fin_two_iff_entries,
      mem_spectrum_fin_two_iff_entries] at ha
    simp [Function.swap, Matrix.vecHead, Matrix.vecTail] at ha
    rcases ha with (h | h) | ha
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination h))
    · have : (a - 3) * (a + 1 / 2) = 0 := by linear_combination ha
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
  intro a ha b hb
  rcases key a ha with rfl | rfl | rfl | rfl <;> rcases key b hb with rfl | rfl | rfl | rfl <;>
    norm_num

/-- All hypotheses of `DeCockDeMoor` hold at once for the `n = 1` instance, so the statement is
not vacuous there. -/
example : NonResonant
    (fromBlocks !![(1 / 2 : ℝ)] 0 0 (!![(1 / 2 : ℝ)] + !![(1 : ℝ)] * (!![(1 : ℝ)])ᵀ)) ∧
    IsDeCockDeMoorSolution !![(1 / 2 : ℝ)] !![(1 : ℝ)] !![(1 : ℝ)] !![(4 / 3 : ℝ)]
      !![(-4 / 5 : ℝ)] !![(4 : ℝ)] ∧
    IsUnit (!![(4 / 3 : ℝ)]).det ∧ IsUnit (!![(-4 / 5 : ℝ)]).det ∧
    IsUnit (1 + !![(4 / 3 : ℝ)] * !![(-4 / 5 : ℝ)]).det := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [mem_spectrum_fromBlocks_iff, mem_spectrum_fin_one_iff, mem_spectrum_fin_one_iff] at ha hb
    simp [Function.swap, Matrix.vecHead] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha hb <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  · simp
  · simp
  · simp
    norm_num

/-- For the `n = 2` instance, `P`, `Q` and `1 + P Q` are nonsingular. -/
example : IsUnit (!![(19 / 3 : ℝ), 7 / 3; 7 / 3, 4 / 3]).det ∧
    IsUnit (!![(5 / 24 : ℝ), -1 / 4; -1 / 4, -1 / 2]).det ∧
    IsUnit
      (1 + !![(19 / 3 : ℝ), 7 / 3; 7 / 3, 4 / 3] *
        !![(5 / 24 : ℝ), -1 / 4; -1 / 4, -1 / 2]).det := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.det_fin_two] <;> norm_num

end Matrix

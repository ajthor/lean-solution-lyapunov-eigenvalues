import Mathlib.Data.Real.Basic

/-!
# Scalar feedback with bounded disturbance

The next state is half the current state plus an additive disturbance. Starting in the unit interval centered at zero, which disturbance bounds preserve that interval?
-/
namespace Feedback

/-- The safe interval is invariant under every disturbance of size at most r. -/
def Invariant (r : ℝ) : Prop :=
  ∀ x w : ℝ, -1 ≤ x → x ≤ 1 → -r ≤ w → w ≤ r → -1 ≤ x / 2 + w ∧ x / 2 + w ≤ 1

/-- Is half a unit of disturbance safe? -/
def Half : Prop := Invariant (1 / 2)

/-- Is a whole unit of disturbance safe? -/
def Whole : Prop := Invariant 1

end Feedback

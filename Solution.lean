import Problem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-- Half the current state and the disturbance each lie in the half interval. -/
theorem solution_Half : Feedback.Half := by
  intro x w hx₁ hx₂ hw₁ hw₂
  constructor <;> linarith

/-- Starting at the upper endpoint, a full unit of disturbance leaves the interval. -/
theorem solution_Whole : ¬ Feedback.Whole := by
  intro h
  have outside := (h 1 1 (by norm_num) le_rfl (by norm_num) le_rfl).2
  norm_num at outside

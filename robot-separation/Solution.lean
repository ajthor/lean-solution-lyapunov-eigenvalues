import Problem
import Mathlib.Tactic.Linarith

/-- An initial gap of at least five leaves a gap of at least one after displacements of magnitude at most two. -/
theorem solution : BoundedSeparation.Problem := by
  intro x y u v hgap hu hv
  linarith only [hgap, hu.2, hv.1]

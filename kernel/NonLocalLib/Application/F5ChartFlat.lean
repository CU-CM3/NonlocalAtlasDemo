module

public import NonLocalLib.Application.F5ChartGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.1: a flat minimizing boundary is a regular graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

variable [NeZero n]

-- claim: F5-t6-1@1
/-- The exponent s/2 works, with a threshold uniform in the minimizer
and in the choice of the unit direction. Coordinates on the base are the
orthogonal hyperplane itself. There is no hypothesis that the origin
belongs to the boundary. -/
theorem flat_graph (hs : 0 < s) (hs' : s < 1) :
    ∃ δ > (0:ℝ), ∀ E : Set X, NullMeasurableSet E vol →
      (∀ F : Set X, NullMeasurableSet F vol →
        (∀ z ∉ ball (0:X) 1, z ∈ F ↔ z ∈ E) →
        perimeter s (ball 0 1) E ≤ perimeter s (ball 0 1) F) →
      ∀ e : X, ‖e‖=1 → (∀ x ∈ edge E, ‖x‖ < 1 → |⟪e,x⟫| ≤ δ) →
      GraphIn (edge E) e (plane e).subtypeₗᵢ (1/2) (s/2) := by
  obtain ⟨δ,hd,h⟩ := graph_measurable (n:=n) hs hs' (half_pos hs) (half_lt_self hs)
  refine ⟨δ,hd,fun E he hm e hu hf => ?_⟩
  obtain ⟨F,hF,hmin,eq⟩ := representative hs hs' he hm
  rw [eq] at hf ⊢
  exact h F hF hmin e ⟨hu,hf⟩

#print axioms flat_graph

end NonLocalLib.Application.F5.Chart

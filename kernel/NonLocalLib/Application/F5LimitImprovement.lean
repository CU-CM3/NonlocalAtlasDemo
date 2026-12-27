module

public import NonLocalLib.Application.F5LimitMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.8: improvement of flatness at every dyadic scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

variable [NeZero n]

-- claim: F5-t6-8@1
/-- A threshold independent of the minimizing set. The boundary is the
two-sided measure support used for the representatives in Section 4.
The minimizing property uses the interaction in Section 2, with fixed
exterior values. Directions may change between scales. -/
theorem dyadic_flatness (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) :
    ∃ N : ℕ, ∀ E : Set X, NullMeasurableSet E vol →
      (∀ F : Set X, NullMeasurableSet F vol →
        (∀ z ∉ ball (0:X) 1, z ∈ F ↔ z ∈ E) →
        perimeter s (ball 0 1) E ≤ perimeter s (ball 0 1) F) →
      (0:X) ∈ edge E →
      (∀ i : ℕ, i ≤ N → ∃ e : X, ‖e‖=1 ∧ ∀ x ∈ edge E, ‖x‖ < ((2:ℝ)^i)⁻¹ →
        |⟪e,x⟫| ≤ (2:ℝ)^(-(i:ℝ)*(1+α))) →
      ∃ directions : ℕ → X, ∀ i, ‖directions i‖=1 ∧ ∀ x ∈ edge E,
        ‖x‖ < ((2:ℝ)^i)⁻¹ → |⟪directions i,x⟫| ≤ (2:ℝ)^(-(i:ℝ)*(1+α)) := by
  obtain ⟨N,step⟩ := infinite_slabs hs hs' ha ha' (harnack (n:=n) hs hs' ha ha')
    (regularity hs hs' ha ha')
  refine ⟨N,fun E he hm h₀ hv => ?_⟩
  obtain ⟨F,hf,hmin,eq⟩ := representative hs hs' he hm
  rw [eq] at h₀ hv ⊢
  apply step F hf hmin h₀
  intro i hi
  obtain ⟨v,hu⟩ := hv i hi
  exact ⟨v,by rw [width_eq]; exact hu⟩

#print axioms dyadic_flatness

end NonLocalLib.Application.F5.Passage

module

public import NonLocalLib.Application.F5ChartScaling
public import NonLocalLib.Application.F5ChartReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 9.4: a half-space tangent cone gives a regular neighborhood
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

open NonLocalLib.Application.F5Stability
variable [NeZero n] {u : ℕ → ℝ}

-- claim: F5-t9-4@1
/-- A single sequence of dilations converging locally in L¹ to a half-space
through zero suffices. The neighborhood is in the original coordinates. -/
theorem tangent_graph (hs : 0 < s) (hs' : s < 1)
    (he : NullMeasurableSet E vol)
    (hm : ∀ F : Set X, NullMeasurableSet F vol →
      (∀ z ∉ ball (0:X) 1, z ∈ F ↔ z ∈ E) →
      perimeter s (ball 0 1) E ≤ perimeter s (ball 0 1) F)
    (h₀ : (0:X) ∈ edge E) (hv : ‖e‖=1)
    (hu : Tendsto u atTop atTop) (h : localL1 (fun j => u j • E) (side e)) :
    ∃ r > (0:ℝ), (0:X) ∈ edge E ∧ GraphIn (edge E) e (plane e).subtypeₗᵢ r (s/2) := by
  let F := toMeasurable vol E
  have hf : MeasurableSet F := measurableSet_toMeasurable _ _
  have eq : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F := he.toMeasurable_ae_eq.symm
  have hm' := unit_finite hs hs' hf (transfer_minimum he hm measurableSet_ball eq)
  have hl := transfer_blowups hu eq h
  have hp := hu.eventually (eventually_gt_atTop 0)
  have ha : ∀ᶠ j in atTop, MeasurableSet (u j • F) := hp.mono fun _ hj => measurable_dilate hj hf
  have h₂ : ∀ᶠ j in atTop, Minimal s (ball 0 2) (u j • F) := by
    filter_upwards [hp,ha,hu.eventually (eventually_ge_atTop 2)] with j hj hj' hb
    have h' := dilate_min hj measurableSet_ball hf hm'
    rw [dilate_unit hj] at h'
    exact shrink measurableSet_ball hj' h' (ball_subset_ball hb)
  obtain ⟨δ,hδ,hreg⟩ := graph_measurable (n:=n) hs hs' (half_pos hs) (half_lt_self hs)
  obtain ⟨j,hj,hf',hmin,hsl⟩ :=
    (hp.and (ha.and (h₂.and (boundary_flat hs hs' hv hl ha h₂ hδ)))).exists
  have h₁ := shrink measurableSet_ball hf' hmin (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2))
  have hg := hreg _ hf' h₁ e ⟨hv,hsl⟩
  rw [edge_dilate hj,← edge_common eq] at hg
  exact ⟨(1/2)/u j,by positivity,h₀,GraphIn.return_scale hj hg⟩

#print axioms tangent_graph

end NonLocalLib.Application.F5.Chart

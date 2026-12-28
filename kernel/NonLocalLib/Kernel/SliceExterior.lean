module

public import NonLocalLib.Kernel.SliceReversal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The exterior contribution is at most a second copy of the interior-start energy -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}

variable {U O : Set (Body d)} {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem reflected_ball (g : Body d → ℝ≥0∞) :
    (∫⁻ ξ in ball (0:Body d) 1, g (-ξ)) = ∫⁻ ξ in ball (0:Body d) 1, g ξ := by
  rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball,
    ← lintegral_neg_eq_self ((ball (0:Body d) 1).indicator g)]
  exact lintegral_congr fun ξ => by simp [Set.indicator]

theorem Projection.outgoing (hs : P.reversible) (hj : Measurable J) (hf : Measurable f)
    (h₀ : f 0 = 0) (hw : Measurable w) (hU : MeasurableSet U) (hz : ∀ x ∉ U, w x = 0)
    (ξ : Body d) (ε C : ℝ) :
    let F := P.density C J f ε w
    (∫⁻ x in O, F (ξ,x)) ≤ (∫⁻ x in U, F (ξ,x)) + ∫⁻ x in U, F (-ξ,x) := by
  intro F
  let g (t : Body d) := U.indicator (fun x => F (t,x))
  have hm : Measurable (g ξ) :=
    ((P.meas_density hj hf hw C ε).comp (measurable_const.prodMk measurable_id)).indicator hU
  have he (t : Body d) : (∫⁻ x in U, F (t,x)) = ∫⁻ x, g t x :=
    (lintegral_indicator hU _).symm
  rw [he,he,← lintegral_add_right_eq_self (g (-ξ)) (ε • ξ),← lintegral_add_left hm]
  refine (setLIntegral_le_lintegral O _).trans ?_
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · exact le_add_right (le_of_eq (Set.indicator_of_mem hx (fun x => F (ξ,x))).symm)
  by_cases hy : x+ε • ξ ∈ U
  · refine le_add_left ?_
    change _ ≤ U.indicator (fun x => F (-ξ,x)) (x+ε • ξ)
    rw [Set.indicator_of_mem hy]
    exact le_of_eq (P.reverse_density hs _ _ _ _ _ _ _).symm
  simp [F,Projection.density,hz _ hx,hz _ hy,P.zero,h₀]

theorem Projection.doubled (hs : P.reversible) (hj : Measurable J) (hf : Measurable f)
    (h₀ : f 0 = 0) (hw : Measurable w) (hU : MeasurableSet U)
    (hz : ∀ x ∉ U, w x = 0) (O : Set (Body d)) (ε C : ℝ) :
    P.potential O C J f ε w ≤ 2 * P.potential U C J f ε w := by
  rw [P.position_first hj hf hw,P.position_first hj hf hw,two_mul]
  let F := P.density C J f ε w
  let L (ξ : Body d) := ∫⁻ x in U, F (ξ,x)
  have hm : Measurable L := (P.meas_density hj hf hw C ε).lintegral_prod_right'
  have h : (∫⁻ ξ in ball (0:Body d) 1, L ξ + L (-ξ)) =
      (∫⁻ ξ in ball (0:Body d) 1, L ξ) + ∫⁻ ξ in ball (0:Body d) 1, L ξ := by
    rw [lintegral_add_left hm,reflected_ball]
  exact (lintegral_mono fun ξ => P.outgoing (O := O) hs hj hf h₀ hw hU hz ξ ε C).trans_eq h

#print axioms reflected_ball
#print axioms Projection.outgoing
#print axioms Projection.doubled
end NonLocalLib.Kernel.SliceLimit

module

public import NonLocalLib.Application.H4FifthKilled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The direct density representation for a stable inverse clock
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
open NonLocalLib.Kernel.RandomTime
variable {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
  {R : Measure Ξ} [IsProbabilityMeasure R] {X : Ξ × ℝ → S}
  {τ : Ξ → ℝ} {f : S → ℝ} {C : ℝ} {e : E →L[ℝ] ℝ}


open NonLocalLib.Kernel.RandomTime

-- claim: H4-t3-1@1
/-- The final integral on p. 987. Only the ordinary stable variable U₁
has a prescribed density. The inverse law follows from the clock. -/
theorem density_formula (H : Stable P U β)
    {g : ℝ → ℝ≥0} (hg : Measurable g)
    (hd : P.map (fun ω => U ω 1) = (volume.restrict (Ioi 0)).withDensity
      (fun r => (g r : ℝ≥0∞)))
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (ht : 0 < t) :
    (∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P) =
      ∫ r in Ioi 0, heat R X τ f ((t/r)^β) * (g r : ℝ) := by
  let m := fun r : ℝ => (t/r)^β
  have hm : Measurable m := (measurable_const.div measurable_id).pow_const β
  have he : P.map (fun ω => (t/U ω 1)^β) = (P.map (fun ω => U ω 1)).map m := by
    rw [Measure.map_map hm (H.clock.meas _ zero_le_one)]
    rfl
  rw [mix_integral R P (killed_measurable hx hτ hf) (H.meas t) (killed_bound hb),
    H.scaling ht,he,hd]
  have hh := heat_measurable R hx hτ hf
  change (∫ s, heat R X τ f s ∂((volume.restrict (Ioi 0)).withDensity
    (fun r => (g r : ℝ≥0∞))).map m) = _
  rw [integral_map hm.aemeasurable hh.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ =>
    mul_comm (g r : ℝ) (heat R X τ f (m r))

#print axioms density_formula

end NonLocalLib.Application.H4.Fifth

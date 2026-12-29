module
public import NonLocalLib.Application.P19ChargeIdentity
public import NonLocalLib.Kernel.UniqueCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · An initial trace condition measured only inside the body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

/-- An interior mean trace, normalized by the full ball volume. -/
def zeroMeanTrace (k : ℕ) (x : SliceField U (Body d)) :=
  ∀ᵐ y ∂surface k (Body d), y ∈ frontier U →
    Tendsto (fun r => (∫ z in U ∩ ball y r, ‖x z‖) / volume.real (ball y r))
      (𝓝[>] (0:ℝ)) (𝓝 0)

theorem mean_to_half (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {y : Body d} (x : SliceField U (Body d))
    (ht : Tendsto (fun r => (∫ z in U ∩ ball y r, ‖x z‖) / volume.real (ball y r))
      (𝓝[>] (0:ℝ)) (𝓝 0)) (e : Body d) :
    traceAt (zeroOutside x) y e 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable (zeroOutside x) :=
    (integrable_indicator_iff hU.measurableSet).mpr ((Lp.memLp x).integrable (by norm_num))
  have hc (r : ℝ) : (∫ z in ball y r, ‖zeroOutside x z‖) = ∫ z in U ∩ ball y r, ‖x z‖ := by
    rw [← Measure.restrict_restrict hU.measurableSet,← integral_indicator hU.measurableSet]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ U <;> simp [zeroOutside,hz]
  unfold traceAt
  simp only [sub_zero]
  refine squeeze_zero (fun r => div_nonneg (integral_nonneg fun _ => norm_nonneg _)
    measureReal_nonneg) (fun r => ?_) ht
  rw [← hc r]
  exact div_le_div_of_nonneg_right (integral_mono_measure
    (Measure.restrict_mono_set _ inter_subset_left) (.of_forall fun _ => norm_nonneg _)
    hi.norm.integrableOn) measureReal_nonneg

theorem zero_charge_of_trace (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ht : zeroMeanTrace k x) :
    boundaryCost k U (zeroOutside x) β W = 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable (zeroOutside x) :=
    (integrable_indicator_iff hU.measurableSet).mpr ((Lp.memLp x).integrable (by norm_num))
  have hz : surface k (Body d) (jumpSet univ (zeroOutside x) ∩ frontier U) = 0 := by
    rw [← compl_compl (jumpSet _ _ ∩ _)]
    change ∀ᵐ y ∂surface k (Body d), y ∉ jumpSet univ (zeroOutside x) ∩ frontier U
    filter_upwards [ht] with y hy hm
    obtain ⟨⟨_,e,p,m,he,hpm,hp,hm'⟩,hf⟩ := hm
    have h (e) := mean_to_half hU hb x (hy hf) e
    exact hpm ((capTrace.unique_same hi hp (h e) he).trans
      (capTrace.unique_same hi (h (-e)) hm' (by simpa using he)))
  rw [boundaryCost,hz,mul_zero]

#print axioms mean_to_half
#print axioms zero_charge_of_trace

end NonLocalLib.Application.P19.IntegralGeometry

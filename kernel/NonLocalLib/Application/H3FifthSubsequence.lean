module

public import NonLocalLib.Application.H3FifthAtOrigin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Testing matrix actions by convergence in probability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}

theorem actions [SecondCountableTopology (E →L[ℝ] E)]
    [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (hc : ∀ w, IsCadlag (A w)) (ha : ∀ t, Measurable (fun w => A w t))
    (hr : ∀ t : ℝ, 1 ≤ t → Tendsto (fun m => atScale B m t) atTop (𝓝 (K t))) :
    TendstoInMeasure Q (fun n : ℕ => fun w => K n (A w 1)) atTop (fun _ => (0:E)) := by
  have ha' := right_limit hc ha (zero_law hs ha)
  rw [tendstoInMeasure_iff_norm] at ha' ⊢
  intro ε he
  apply (ha' ε he).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he' := fixed_ratio hs hn (hr n (by exact_mod_cast hn))
  have hm : MeasurableSet {x : E | ε ≤ ‖x - 0‖} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
  have hb := congrArg (fun μ : Measure E => μ {x : E | ε ≤ ‖x - 0‖}) he'
  have hj : Measurable (fun w => K n (A w 1)) := (K n).continuous.measurable.comp (ha 1)
  rw [Measure.map_apply hj hm,
    Measure.map_apply (ha _) hm] at hb
  exact hb.symm

omit [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem controlled_action {S : ℕ → E →L[ℝ] E} (he : 0 < ε) (hs : ∀ n, ε ≤ ‖S n‖)
    (x : E) (hx : Tendsto (fun n => S n x) atTop (𝓝 0)) :
    Tendsto (fun n => (‖S n‖⁻¹ • S n) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun n => ε⁻¹ * ‖S n x‖) atTop (𝓝 0) := by
    simpa using hx.norm.const_mul ε⁻¹
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  change ‖‖S n‖⁻¹ • S n x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ he (hs n))
    (norm_nonneg _)

#print axioms actions

end Variation

end NonLocalLib.Application.H3Fifth

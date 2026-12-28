module

public import NonLocalLib.Application.H3FifthScalingLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A vanishing spatial limit at the time origin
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

theorem zero_law [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (ha : ∀ t, Measurable (fun w => A w t)) : ∀ᵐ w ∂Q, A w 0 = 0 := by
  have h₁ := fixed_time hs (le_refl 0)
  have h₂ : TendstoInDistribution (fun _ : ℝ => fun _ : Ω => (0:E))
      atTop (fun _ : W => (0:E)) (fun _ => P) Q := by simp
  have he : (fun r : ℝ => fun ω => scaled B Y r ω 0) = (fun _ _ => (0:E)) := by
    funext r ω
    simp [scaled,walk]
  rw [he] at h₁
  have hh := tendstoInDistribution_unique _ h₁ h₂
  have hz := congrArg (fun μ : Measure E => μ {x | x ≠ 0}) hh
  have hm : MeasurableSet {x : E | x ≠ 0} := (measurableSet_singleton (0:E)).compl
  rw [Measure.map_apply (ha 0) hm,Measure.map_apply measurable_const hm] at hz
  rw [ae_iff]
  simpa [Set.preimage] using hz

omit [NormedSpace ℝ E] in
theorem right_limit (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t)) (hz : ∀ᵐ w ∂Q, A w 0 = 0) :
    TendstoInMeasure Q (fun n : ℕ => fun w => A w (n:ℝ)⁻¹) atTop (fun _ => (0:E)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.mpr (by exact_mod_cast hn)
  apply tendstoInMeasure_of_tendsto_ae (fun n => (ha _).aestronglyMeasurable)
  filter_upwards [hz] with w hw
  rw [← hw]
  exact ((hc w).isRightContinuous 0).tendsto.comp ht

#print axioms zero_law

end Variation

end NonLocalLib.Application.H3Fifth

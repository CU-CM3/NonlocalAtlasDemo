module

public import NonLocalLib.Application.E6LocalOrderCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutoff flux of a single local time step
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E]

open NonLocalLib.Kernel.Cutoff

theorem LocalStep.flux (t : LocalStep m h w f) (hm : 0 < m) (hf : Integrable f)
    (β : ContDiffBump (0:E)) (n : ℕ) :
    |Cutoff.change volume (fun n => scale (radius n) β) w f n| ≤
      ∫ z : E × ℝ, |w z.1| ^ m * Cutoff.dilate 2 (radius n) (fun x => h * localOp β x) z.1
        ∂volume.prod (Measure.dirac (0:ℝ)) := by
  have hR := zero_lt_one.trans_le (radius_ge n)
  let ψ : E → ℝ := scale (radius n) β
  have hs : ContDiff ℝ ∞ ψ := β.contDiff.comp (contDiff_const.smul contDiff_id)
  have hk : HasCompactSupport ψ := β.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  have hb : ∀ᵐ x, ‖ψ x‖ ≤ 1 := (exhaust β volume).bound n
  have he : Cutoff.change volume (fun n => scale (radius n) β) w f n =
      -(h * localTest (pressure m ∘ w) ψ) := by
    rw [← t.equation _ hs hk,neg_sub]
    unfold Cutoff.change E5Tests.dual
    rw [← integral_sub (t.finite.mul_bdd hs.continuous.aestronglyMeasurable hb)
      (hf.mul_bdd hs.continuous.aestronglyMeasurable hb)]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  let F := fun x => h * (localOp ψ x * (pressure m ∘ w) x)
  have hF : Integrable F := (t.flux_int hm hs hk).const_mul _
  rw [he,abs_neg,localTest,← integral_const_mul,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm F).trans
  have hi : (∫ x, ‖F x‖) =
      ∫ z : E × ℝ, ‖F z.1‖ ∂volume.prod (Measure.dirac (0:ℝ)) := by
    rw [integral_prod _ (hF.norm.comp_fst _)]
    simp only [integral_const,probReal_univ,one_smul]
  rw [hi]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [F,ψ,Real.norm_eq_abs,Function.comp_apply,abs_mul, E6Dissipation.size hm,
    local_scale hR β.contDiff β.hasCompactSupport, Cutoff.dilate,
    abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  ring

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder

module

public import NonLocalLib.Application.E6InitialResults
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Changing the time scale of the whole-space solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

theorem dilate_ae (hc : 0 < c) {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) :
    ∀ᵐ t : ℝ, P (c*t) := (Measure.quasiMeasurePreserving_smul volume hc.ne').ae h

theorem dilate_int (hc : 0 < c) {F : ℝ → Y} (h : IntegrableOn F (Ioc (c*a) (c*b))) :
    IntegrableOn (fun t => F (c*t)) (Ioc a b) := by
  have ht := ((integrable_indicator_iff measurableSet_Ioc).mpr h).comp_mul_left' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioc]
  refine ht.congr (Eventually.of_forall fun t => ?_)
  simp only [indicator_apply,mem_Ioc,mul_lt_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc]

theorem integral_change (hc : 0 < c) (F : ℝ → ℝ) :
    c * (∫ t in Ioc a b, F (c*t)) = ∫ t in Ioc (c*a) (c*b), F t := by
  have he := Measure.integral_comp_mul_left ((Ioc (c*a) (c*b)).indicator F) c
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  simp only [indicator_apply,mem_Ioc,mul_lt_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc,
    abs_of_pos (inv_pos.mpr hc),smul_eq_mul] at he ⊢
  rw [he,mul_inv_cancel_left₀ hc.ne']

theorem dilate_sq (hc : 0 < c) {F : ℝ → Y} (h : MemLp F 2 (volume.restrict (Ioi 0))) :
    MemLp (fun t => F (c*t)) 2 (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun t => F (c*t)) (volume.restrict (Ioi 0)) := by
    have hm := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr h.aestronglyMeasurable
    have h' := hm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hc.ne')
    rw [← aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    simp only [Function.comp_def,indicator_apply,mem_Ioi,smul_eq_mul,mul_pos_iff_of_pos_left hc] at h' ⊢
    exact h'
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  exact (integrableOn_Ioi_comp_mul_left_iff (fun t => ‖F t‖^2) 0 hc).mpr (by rw [mul_zero];exact hi)

#print axioms dilate_sq
#print axioms integral_change

end Clock

end NonLocalLib.Application.E6Continue

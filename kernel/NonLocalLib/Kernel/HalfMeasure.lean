module

public import NonLocalLib.Kernel.HalfComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage to positive displacements

A radial density k(|s|) on the real line gives the measure 2 k(s) ds
on s > 0. The total mass need not be finite. Its second moment is fixed
by the normalization of the original full-line kernel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- Split a translated row into the two positive directions. -/
theorem halves {F : ℝ → ℝ} (i : Integrable F) (x : ℝ) :
    (∫ s in Ioi (0:ℝ), F (x+s) + F (x-s)) = ∫ y, F y := by
  have right : IntegrableOn (fun s => F (x+s)) (Ioi (0:ℝ)) :=
    (i.comp_add_left x).integrableOn
  have left : IntegrableOn (fun s => F (x-s)) (Ioi (0:ℝ)) :=
    (i.comp_sub_left x).integrableOn
  have neg : (∫ s in Ioi (0:ℝ), F (x-s)) = ∫ s in Iio (0:ℝ), F (x+s) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio]
    conv_lhs => rw [← integral_neg_eq_self _ volume]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      simp [Set.indicator_apply,sub_neg_eq_add])
  rw [integral_add right left,neg,← integral_Iic_eq_integral_Iio,← compl_Ioi,
    integral_add_compl measurableSet_Ioi (i.comp_add_left x),integral_add_left_eq_self]

variable {k : ℝ → ℝ≥0} {δ : ℝ}

/-- The weight factor already includes both orientations. -/
def increments (k : ℝ → ℝ≥0) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun s => ((2*k s : ℝ≥0) : ℝ≥0∞))

def moment (k : ℝ → ℝ≥0) (s : ℝ) := (k |s| : ℝ) * s^2

structure Radial (k : ℝ → ℝ≥0) (δ : ℝ) : Prop where
  measurable : Measurable k
  supported : ∀ s, δ < s → k s = 0
  finite : Integrable (moment k)
  unit : (∫ s, moment k s) = 1

theorem Radial.density (p : Radial k δ) : Measurable (fun s => 2*k s) :=
  measurable_const.mul p.measurable

theorem Radial.transfer (p : Radial k δ) {g F : ℝ → ℝ}
    (i : IntegrableOn F (Ioi 0)) (eq : ∀ s, 0 < s → 2*(k s : ℝ) * g s = F s) :
    Integrable g (increments k) ∧
      (∫ s, g s ∂increments k) = (∫ s in Ioi (0:ℝ), F s) := by
  have e : (fun s => (2*k s) • g s) =ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [NNReal.smul_def, smul_eq_mul, NNReal.coe_mul,NNReal.coe_ofNat] using eq s hs
  unfold increments
  rw [integrable_withDensity_iff_integrable_smul p.density,
    integral_withDensity_eq_integral_smul p.density]
  exact ⟨i.congr e.symm,integral_congr_ae e⟩

theorem Radial.horizon (p : Radial k δ) : Horizon (increments k) δ := by
  have i : IntegrableOn (fun s => moment k (0+s) + moment k (0-s)) (Ioi 0) :=
    ((p.finite.comp_add_left 0).add (p.finite.comp_sub_left 0)).integrableOn
  have h := p.transfer (g := fun s => s^2) i (by
    intro s hs
    simp only [moment,zero_add,zero_sub,abs_neg,abs_of_pos hs]
    ring)
  refine ⟨?_,h.1,h.2.trans ((halves p.finite 0).trans p.unit)⟩
  unfold increments
  apply (ae_withDensity_iff p.density.coe_nnreal_ennreal).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs hn
  refine ⟨(mem_Ioi.mp hs).le,le_of_not_gt ?_⟩
  intro bad
  exact hn (by simp [p.supported _ bad])

end NonLocalLib.Kernel.HalfRow

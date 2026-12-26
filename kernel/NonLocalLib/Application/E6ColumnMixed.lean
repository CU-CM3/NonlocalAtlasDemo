module

public import NonLocalLib.Application.E6ColumnVoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Continuity under positive profile dilation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

theorem mixed (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : Continuous v) (hkv : HasCompactSupport v) :
    Continuous (fun a : ℝ => moment σ (fun y => u (a*y)) v) := by
  obtain ⟨C,hC⟩ := hku.exists_bound_of_continuous hu
  refine continuous_iff_continuousAt.mpr fun a => ?_
  unfold ContinuousAt moment
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖y^(1-σ)*v y‖ * C)
  · refine Eventually.of_forall fun r => ?_
    exact ((measurable_id.pow_const (1-σ)).mul
      (((hu.comp (continuous_const.mul continuous_id)).mul hv).measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun y => ?_
    rw [mul_comm (u (r*y)),← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC (r*y)) (norm_nonneg _))
  · exact (weighted_int hσ hv hkv).norm.mul_const _
  exact Eventually.of_forall fun y =>
    (continuous_const.mul ((hu.comp (continuous_id.mul continuous_const)).mul continuous_const)).tendsto a

theorem mixed_continuous (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) (ha : 0 < a) :
    ContinuousAt (fun r => ⟪voice hσ p r,column hσ q⟫) a := by
  have h₁ := mixed hσ p.smooth.continuous p.compact q.smooth.continuous q.compact
  have h₂ := mixed hσ (p.smooth.continuous_deriv le_rfl) p.compact.deriv
    (q.smooth.continuous_deriv le_rfl) q.compact.deriv
  have hi := continuousAt_id.inv₀ ha.ne'
  have h₃ : ContinuousAt (fun r : ℝ => Real.sqrt (r^σ)) a :=
    (continuous_rpow_const hσ.1.le).sqrt.continuousAt
  apply (h₃.mul (((h₁.continuousAt).comp hi).add
    (hi.mul ((h₂.continuousAt).comp hi)))).congr
  filter_upwards [lt_mem_nhds ha] with r hr
  simp only [Pi.mul_apply,Pi.add_apply,Pi.inv_apply,Function.comp_apply,id_eq,voice,real_inner_smul_left,re_inner,pairing,
    Complex.ofReal_re]
  rw [change_height (inv_pos.mpr hr),dilated (inv_pos.mpr hr)]
  unfold moment
  rw [← integral_const_mul]
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

#print axioms mixed_continuous

end Column

end NonLocalLib.Application.E6Continue

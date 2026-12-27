module

public import NonLocalLib.Application.I6GradedReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One half of the reference-cell Poincaré argument
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

namespace Region
variable (R : Region d)


def Along (h : ℝ) (f : Plane d → Z) (g : Plane d → ℝ) : Prop :=
  ∀ x ∈ R.cell, ∀ z ∈ R.cell, ∀ t ∈ Ioo (0:ℝ) 1,
    ∃ v, HasDerivAt (fun r => f (chord x z r)) v t ∧ ‖v‖^2 ≤ h^2 * g (chord x z t)

omit [CompleteSpace Z] in
theorem curve_bound {f : ℝ → Z} {g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v, HasDerivAt f v t ∧ ‖v‖^2 ≤ g t) :
    ‖f 0 - f 1‖^2 ≤ ∫ t in Icc (0:ℝ) 1, g t := by
  let w := f 1 - f 0
  let q := fun t => 2 * ⟪w,f t⟫
  let b := fun t => ‖w‖^2 + g t
  have hq : Continuous q := continuous_const.mul (continuous_const.inner hf)
  have hb : IntegrableOn b (Icc 0 1) :=
    (continuous_const.add hg).continuousOn.integrableOn_Icc
  have h (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt q (deriv q t) t ∧ deriv q t ≤ b t := by
    obtain ⟨v,hv,le⟩ := hd t ht
    have e : HasDerivAt q (2 * ⟪w,v⟫) t := by
      simpa only [inner_zero_left,add_zero] using
        ((hasDerivAt_const t w).inner ℝ hv).const_mul 2
    rw [e.deriv]
    have ht := sq_nonneg ‖w-v‖
    rw [norm_sub_sq_real] at ht
    exact ⟨e, by unfold b; linarith only [ht,le]⟩
  have he := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
    hq.continuousOn (fun x hx => (h x hx).1.hasDerivWithinAt) hb (fun x hx => (h x hx).2)
  have hq' : q 1 - q 0 = 2*‖w‖^2 := by
    unfold q
    rw [← mul_sub,← inner_sub_right]
    exact congrArg (fun r : ℝ => 2*r) (real_inner_self_eq_norm_sq w)
  rw [hq',intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at he
  unfold b at he
  rw [integral_add (integrableOn_const (by finiteness)) hg.continuousOn.integrableOn_Icc,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul] at he
  rw [norm_sub_rev]
  change ‖w‖^2 ≤ _
  linarith only [he]

end Region

end Reference

end NonLocalLib.Application.I6.Graded

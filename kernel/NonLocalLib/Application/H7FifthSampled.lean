module

public import NonLocalLib.Application.H7FifthPower
public import NonLocalLib.Application.H7FifthClock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Integrability of the sampled memory with respect to the same positive measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
variable {j s : ℝ} {x y : ℂ} {μ : Measure ℝ}

def sampleCost (x : ℂ) := 4 + 6/‖discreteBase x‖

theorem sample_bound (h : Strip x d j) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : 0 < s) : ‖sampled x s‖ ≤ sampleCost x * (s/(1+s)) := by
  have ht := tick_ne h.nonzero h.size
  have hx := norm_pos_iff.mpr (base_ne ht)
  have hb : Cone d (-j) (discreteBase x) :=
    tick_cone h.direction h.sign hd h.imag ht
  have he := hb.norm_move (by rw [abs_neg,h.sign]) hd hd' (relax_pos hs).le
  have hp := norm_pos_iff.mpr (hb.nz (relax_pos hs))
  have ht' := norm_sub_le (discreteBase x+(relax s:ℂ)) (discreteBase x)
  rw [add_sub_cancel_left,Complex.norm_of_nonneg (relax_pos hs).le] at ht'
  have h₁ : s⁻¹ ≤ 1+relax s := by
    have h₂ := Real.add_one_le_exp (-s)
    rw [Real.exp_neg] at h₂
    have ho := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
    unfold relax
    field_simp
    nlinarith [(le_div_iff₀ (Real.exp_pos s)).mp
      (by rw [one_div];exact h₂ : -s+1 ≤ 1/Real.exp s)]
  have h₂ : 2 ≤ (6/‖discreteBase x‖)*‖discreteBase x+(relax s:ℂ)‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hx]
    linarith
  have hm : 1+s⁻¹ ≤ sampleCost x * ‖discreteBase x+(relax s:ℂ)‖ := by
    rw [sampleCost,add_mul]
    linarith
  change ‖(discreteBase x + (relax s:ℂ))⁻¹‖ ≤ _
  rw [norm_inv,← one_div,← mul_div_assoc]
  apply (div_le_div_iff₀ hp (by positivity : 0 < 1+s)).mpr
  have hl := mul_le_mul_of_nonneg_left hm hs.le
  rw [mul_add,mul_one,mul_inv_cancel₀ hs.ne'] at hl
  linarith

theorem weighted_sample_bound (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (h : Strip x d j) (hd : 0 ≤ d) (hd' : d ≤ 1) (hs : 0 < s) :
    ‖density α τ s • sampled x s‖ ≤
      (normalization α τ * sampleCost x)*(s^(α-1)/(1+s)) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (density_pos ha ha' ht hs)]
  refine (mul_le_mul_of_nonneg_left (sample_bound h hd hd' hs)
    (density_pos ha ha' ht hs).le).trans_eq ?_
  rw [density,← power_times hs]
  ring

theorem sampled_integrable (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (h : Strip x d j) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    Integrable (sampled x) (spectrum α τ) := by
  apply spectrum_integrable (g := fun s => density α τ s • sampled x s) ha ha' ht _ (fun _ _ => rfl)
  have hm : Measurable (sampled x) := measurable_reciprocal relax_meas discreteBase x
  apply ((stieltjes_integrable_real ha ha' zero_lt_one).const_mul
    (normalization α τ * sampleCost x)).mono' ((density_meas _ _).smul hm).aestronglyMeasurable
  exact positive_ae.mono fun _ hs => weighted_sample_bound ha ha' ht h hd hd' hs

#print axioms sampled_integrable

end NonLocalLib.Application.H7.Fifth

module

public import NonLocalLib.Application.E6StepRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · An implicit scalar supersolution bounds the actual resolvent

The inner product of the energy lifts is a double integral against
Lebesgue measure. A row bound for each active point controls the entire
level test, and a strict scalar supersolution forces that test to vanish.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepBound
open Set MeasureTheory Filter Real Module E5Tests E6StepMoment E6StepCut E6StepRows
open E6Coercivity E6Dissipation E12Energy E6Conservation E6MildTests
open NonLocalLib.Kernel
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} {u f : E → ℝ} {m b σ c p J h B : ℝ}
    {G W : Energy (jumps μ σ c)}

theorem pairing (hc : 0 < c) (hg : Power (jumps μ σ c) m u G)
    (hw : Test (jumps μ σ c) (response m b ∘ u) W) :
    Integrable (work u σ c m b) (μ.prod μ) ∧ ⟪G,W⟫ = ∫ z, work u σ c m b z ∂μ.prod μ := by
  let D := fun z : E × E => ENNReal.ofReal (c * kernel σ z)
  let w := fun z => inc (ImplicitFlow.pressure m ∘ u) z * inc (response m b ∘ u) z
  have hD : Measurable D := by unfold D kernel radial; fun_prop
  have hD' : ∀ᵐ z ∂μ.prod μ, D z < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => ⟪G z,W z⟫) =ᵐ[jumps μ σ c] w := by
    filter_upwards [hg.rep,hw.rep] with z hz hz'
    rw [Real.inner_apply,hz,hz']
  have hi : Integrable w ((μ.prod μ).withDensity D) :=
    (L2.integrable_inner (𝕜 := ℝ) G W).congr he
  have hw' : (fun z => (D z).toReal • w z) = work u σ c m b := by
    funext z
    unfold D w work inc form
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (show 0 ≤ kernel σ z from rad_nn _ _)),
      smul_eq_mul]
    ring
  constructor
  · rw [← hw']
    exact (integrable_withDensity_iff_integrable_smul' hD hD').mp hi
  rw [L2.inner_def,integral_congr_ae he]
  change (∫ z, w z ∂(μ.prod μ).withDensity D) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD hD',hw']

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem upper (hm : 0 < m) (hb : 0 < b)
    (hs : E6Jump.Step μ (jumps μ σ c) m h u f G)
    (hw : Test (jumps μ σ c) (response m b ∘ u) W)
    (hi : Integrable f μ) (hf : Cap μ f B) (hu : Measurable u) :
    h*⟪G,W⟫ ≤ (B-b) * ∫ x, |response m b (u x)| ∂μ := by
  have ht : E6Jump.Trace μ m (response m b ∘ u) := by
    have hi' : Integrable (response m b ∘ u) μ :=
      (response_int hm hb hu hs.finite).mono' hw.meas.aestronglyMeasurable
        (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact le_rfl)
    have hc : Cap μ (response m b ∘ u) 1 := Eventually.of_forall fun _ => cut_bound _ _
    exact finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le)) hi' hc
  have he := hs.equation _ _ hw ht
  rw [real_inner_smul_left] at he
  have he' : h*⟪G,W⟫ = E5Tests.dual μ f (response m b ∘ u) -
      E5Tests.dual μ u (response m b ∘ u) := by linarith
  rw [he',E5Tests.dual,E5Tests.dual,← integral_sub (hw.pair hi) (hw.pair hs.finite),
    ← integral_const_mul]
  apply integral_mono_ae ((hw.pair hi).sub (hw.pair hs.finite))
    ((response_int hm hb hu hs.finite).const_mul _)
  filter_upwards [hf] with x hx
  have h₁ := le_abs_self (f x * response m b (u x))
  rw [abs_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  simp only [Pi.sub_apply,Function.comp_apply,sub_mul]
  exact sub_le_sub h₂ (response_sign hm hb _)

variable [μ.IsAddHaarMeasure] [Nontrivial E]

theorem limit (hp : 0 < p) (hσ : 0 < σ) (hc : 0 < c) (hm : 0 < m) (hh : 0 < h)
    (hb : 0 < b) (hJ : 0 < J) (hs : E6Jump.Step μ (jumps μ σ c) m h u f G)
    (hi : Integrable f μ) (hf : Cap μ f B) (hu : Measurable u)
    (hint : Integrable (fun x => |u x|^p) μ) (hM : mass μ p u ≤ J)
    (hB : B < b + h*rate μ m p σ c J*b^(1 + decay E m p σ)) :
    Cap μ u b := by
  obtain ⟨W,hw⟩ := response_test hs b
  obtain ⟨hF,he⟩ := pairing hc hs.power hw
  have hψ := response_int hm hb hu hs.finite
  have h₀ (x : E) : |truncated u b x|^p ≤ |u x|^p := by
    rw [truncated,abs_of_nonneg (le_min (abs_nonneg _) hb.le)]
    exact rpow_le_rpow (le_min (abs_nonneg _) hb.le) (min_le_left _ _) hp.le
  have ht : Integrable (fun x => |truncated u b x|^p) μ := by
    apply hint.mono' (show Measurable (fun x => |truncated u b x|^p) by
      unfold truncated; fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      exact h₀ x
  have ht' : powerMass μ p (truncated u b) ≤ J := (integral_mono ht hint h₀).trans hM
  have hnn : ∀ᵐ x ∂μ, 0 ≤ |truncated u b x|^p :=
    Eventually.of_forall fun x => by positivity
  rcases (show 0 ≤ powerMass μ p (truncated u b) from integral_nonneg_of_ae hnn).eq_or_lt
    with hz|hP
  · filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn ht).mp hz.symm] with x hx
    by_contra! h
    change |truncated u b x|^p = 0 at hx
    rw [truncated,min_eq_right h.le,abs_of_pos hb] at hx
    exact (rpow_pos_of_pos hb _).ne' hx
  have hl : rate μ m p σ c J * b^(1 + decay E m p σ) *
      (∫ x, |response m b (u x)| ∂μ) ≤ ⟪G,W⟫ := by
    rw [he,integral_prod _ hF,← integral_const_mul]
    apply integral_mono_ae (hψ.const_mul _) hF.integral_prod_left
    filter_upwards [hF.prod_right_ae] with x hx
    exact row hp hσ hc hm hb hJ ht' hP ht x hx
  have hh' := (mul_le_mul_of_nonneg_left hl hh.le).trans (upper hm hb hs hw hi hf hu)
  have hz : (∫ x, |response m b (u x)| ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => abs_nonneg _))
    by_contra! hpos
    have h₁ : B-b < h*(rate μ m p σ c J * b^(1 + decay E m p σ)) := by linarith
    exact (mul_lt_mul_of_pos_right h₁ hpos).not_ge (by rwa [mul_assoc h] )
  have hz' := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => abs_nonneg (response m b (u x))) hψ).mp hz
  filter_upwards [hz'] with x hx
  exact (response_zero hm hb _).mp (abs_eq_zero.mp hx)

#print axioms limit

end NonLocalLib.Application.E6StepBound

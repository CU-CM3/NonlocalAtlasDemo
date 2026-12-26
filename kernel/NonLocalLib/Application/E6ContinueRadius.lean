module

public import NonLocalLib.Application.E6ContinueTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Matching the spatial radius to the time scale

Take R^σ = 32 K t. Then each mass loss is at most 1/16 of the input
norm up to time 2t. The volume factor in the central estimate cancels
the time decay exactly. The relative increment threshold can therefore
be chosen independently of the time, center and datum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open E6StepRows E6StepIteration E6TimePairing Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c t s h R K δ : ℝ}
    {J : Resolver μ} {T : Flow (bounded μ)}

def size (σ K t : ℝ) := (64*K*(t/2))^σ⁻¹

theorem size_pos (hK : 0 < K) (ht : 0 < t) (σ : ℝ) : 0 < size σ K t := by
  unfold size
  positivity

theorem size_flux (hσ : 0 < σ) (hK : 0 < K) (ht : 0 < t) :
    (size σ K t)^(-σ) * K * (2*t) = 1/16 := by
  rw [rpow_neg (size_pos hK ht _).le,size,rpow_inv_rpow (by positivity) hσ.ne']
  field_simp
  norm_num

def volumeFactor (μ : Measure E) (σ K : ℝ) :=
  (2:ℝ)^(finrank ℝ E) * (64*K)^((ratio E σ)⁻¹) * μ.real (ball 0 1)

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem volume_cancel (μ : Measure E) (hK : 0 < K) (ht : 0 < t) (σ : ℝ) :
    (t/2)^(-(ratio E σ)⁻¹) *
      ((2*size σ K t)^(finrank ℝ E)*μ.real (ball 0 1)) = volumeFactor μ σ K := by
  have he : (size σ K t)^(finrank ℝ E) = (64*K)^((ratio E σ)⁻¹) *
      (t/2)^((ratio E σ)⁻¹) := by
    rw [size,← Real.rpow_mul_natCast (by positivity),
      show σ⁻¹ * (finrank ℝ E : ℝ) = (ratio E σ)⁻¹ by
        rw [ratio,inv_div,div_eq_inv_mul],Real.mul_rpow (by positivity) (by positivity)]
  rw [mul_pow,he,rpow_neg (half_pos ht).le,volumeFactor]
  have h₀ := rpow_pos_of_pos (half_pos ht) (ratio E σ)⁻¹
  field_simp

def factor (μ : Measure E) (σ c K : ℝ) :=
  2*constant 1*scale μ 1 1 σ c*volumeFactor μ σ K

omit [BorelSpace E] in
theorem threshold (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : 0 < σ)
    (hc : 0 < c) (hK : 0 < K) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ*factor μ σ c K ≤ 1/64 := by
  have hf : 0 ≤ factor μ σ c K := by
    have hp := constant_pos 1
    have hq := heat_scale μ hσ hc
    unfold factor volumeFactor
    positivity
  refine ⟨1/(64*(1+factor μ σ c K)),by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 64*(1+factor μ σ c K))]
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 64*(1+factor μ σ c K))]
  linarith

variable {z : E} {ψ : E → ℝ} {f : bounded μ}

theorem center (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t) (hh : 0 < h)
    (hδ : 0 < δ) (hb : h ≤ δ*t) (hK : 0 < K)
    (hd : δ*factor μ σ c K ≤ 1/64)
    (hw : Window μ σ c K (size σ K t) z ψ) (f : bounded μ) :
    (∫ x, |S T (t+h) f.val x - S T t f.val x| * ψ x ∂μ) ≤ ‖f.val‖/8 := by
  obtain ⟨hi,he⟩ := quadratic hσ hc hT ht hh hδ hb f
  have hR := size_pos hK ht σ
  have hs := (hw.core hR _ _ hi).trans (mul_le_mul_of_nonneg_right he (by positivity))
  have heq : (2*δ*constant 1*scale μ 1 1 σ c * (t/2)^(-(ratio E σ)⁻¹) * ‖f.val‖^2) *
      ((2*size σ K t)^(finrank ℝ E)*μ.real (ball 0 1)) =
      δ*factor μ σ c K*‖f.val‖^2 := by
    rw [factor,← volume_cancel μ hK ht σ]
    ring
  rw [heq] at hs
  have h₂ := hs.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ ‖f.val‖/8)
  linarith only [h₂]

theorem tail (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t) (hs : 0 < s)
    (hst : s ≤ 2*t) (hK : 0 < K) (hw : Window μ σ c K (size σ K t) z ψ)
    (hf : Localized (size σ K t) z f) :
    ‖S T s f.val‖ - lin μ ψ (S T s f.val) ≤ ‖f.val‖/16 := by
  have hR := size_pos hK ht σ
  apply (sub_le_sub (norm_le hT hs f.val) le_rfl).trans
  apply (hw.observe hσ hc hK hR hT hs hf).trans
  apply (mul_le_mul_of_nonneg_left hst (by positivity :
      0 ≤ size σ K t ^ (-σ)*K*‖f.val‖)).trans_eq
  linarith only [congrArg (fun x : ℝ => x*‖f.val‖) (size_flux hσ.1 hK ht)]

#print axioms center
#print axioms tail

end Linear

end NonLocalLib.Application.E6Continue

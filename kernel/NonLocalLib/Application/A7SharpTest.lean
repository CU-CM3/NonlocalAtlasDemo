module

public import NonLocalLib.Application.A7GaussianData
public import NonLocalLib.Application.A7Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A7 · An explicit residual of two for the norm coefficient

Use Gaussian kernel and negative Gaussian datum, in dimension one.
The angular second-order coefficient is 1/(4π).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open GaussianPacket

theorem basic_kernel : Law base := by
  exact ⟨fun x => by simp [base],fun x => (exp_pos _).le,base_mass⟩

theorem basic_expansion : angularExpansion base 2 GaussianPacket.rate := by
  let c := GaussianPacket.rate
  have hc : 0 < c := rate_pos
  have he (x : ℝ) : (angular base x).re = exp (-(c * x^2)) := by
    change (𝓕 (fun y => (base y:ℂ)) ((2*π)⁻¹ * x)).re = _
    rw [base_fourier,Complex.ofReal_re,base]
    congr 1
    unfold c GaussianPacket.rate
    field_simp
    ring
  unfold angularExpansion
  simp_rw [he,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have ht : Tendsto (fun x : ℝ => c / (1+c*x^2)) (𝓝[≠] 0) (𝓝 c) := by
    have h : ContinuousAt (fun x : ℝ => c / (1+c*x^2)) 0 := by fun_prop (disch:=positivity)
    simpa using h.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hh : x ≠ 0 := hx
    have h : exp (-(c * x^2)) ≤ 1 / (1+c*x^2) := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [add_one_le_exp (c*x^2)])
    rw [le_div_iff₀ (sq_pos_of_ne_zero hh)]
    apply le_trans _ (sub_le_sub_left h 1)
    apply le_of_eq
    field_simp
    ring
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh : x ≠ 0 := hx
  rw [div_le_iff₀ (sq_pos_of_ne_zero hh)]
  change _ ≤ c * x^2
  linarith only [add_one_le_exp (-(c*x^2))]

theorem peak_one : attractor 2 GaussianPacket.rate (0:ℝ) = 1 := by
  have he : multiplier (X:=ℝ) 2 (coefficientInCycles 2 GaussianPacket.rate) =
      fun ξ : ℝ => (base ξ : ℂ) := by
    funext ξ
    rw [multiplier,base,Real.norm_eq_abs,Real.rpow_two,sq_abs,coefficientInCycles,Real.rpow_two]
    have h : GaussianPacket.rate * (2*π)^2 = π := by unfold GaussianPacket.rate; field_simp; norm_num
    rw [h,neg_mul]
  rw [attractor,he,Real.fourierInv_eq_fourier_neg,neg_zero,base_fourier]
  simp [base]

-- claim: A7-t1@2
/-- A concrete value for the failure of the norm coefficient with
integrable signed data and integrable transform, Theorem 1, p. 273. -/
theorem residual_two :
    Continuous base ∧ Law base ∧ angularExpansion base 2 GaussianPacket.rate ∧
    Integrable (angular (⇑(datum (-1)))) ∧
    Tendsto (fun t => ⨆ x : ℝ, ‖rescaled base 2 (datum (-1)) t x -
      (↑‖datum (-1)‖ : ℂ) * attractor 2 GaussianPacket.rate x‖) atTop (𝓝 2) := by
  have h := (signed_profile basic_kernel (by norm_num : (0:ℝ) < 2)
    rate_pos basic_expansion (datum_hat (-1))).2.1
  have ht := profile_distance h ‖datum (-1)‖
  rw [datum_integral,peak_one,norm_one,mul_one,
    show |(-1:ℝ)-‖datum (-1)‖| = 2 by rw [datum_norm]; norm_num] at ht
  exact ⟨by unfold base; fun_prop,basic_kernel,basic_expansion,datum_hat _,ht⟩

#print axioms residual_two

end NonLocalLib.Application.A7.Fifth

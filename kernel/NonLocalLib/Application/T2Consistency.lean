module

public import NonLocalLib.Application.T2Domain
public import NonLocalLib.Application.T2Duhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# T2 · Consistency on finite-rate translation averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open scoped Interval
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.LinearEvolution

structure Rate (μ : Measure ℝ) (δ : ℝ) : Prop where
  support : ∀ᵐ h ∂μ, h ∈ Icc 0 δ
  first : Integrable (fun h => h) μ
  unit : (∫ h, h ∂μ) = 1

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {t h r δ B : ℝ} {u d : X}

lemma translation_error (hu : Tangent u d) (b : ∀ z ∈ Icc (0:ℝ) r, ‖shift z d - d‖ ≤ B)
    (hh : h ∈ Icc 0 r) :
    ‖shift h u - u - h • d‖ ≤ B * h := by
  have p := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := orbit u) (f' := fun s => shift s d) (a := (0:ℝ)) (b := h)
    (fun s _ => hu s) ((continuous_shift d).intervalIntegrable 0 h)
  simp only [orbit,shift_zero] at p
  have e : (∫ z in (0:ℝ)..h, shift z d - d) = shift h u - u - h • d := by
    rw [intervalIntegral.integral_sub ((continuous_shift d).intervalIntegrable _ _)
      intervalIntegrable_const,p,intervalIntegral.integral_const,sub_zero]
  have est (z) (hz : z ∈ Ι (0:ℝ) h) : ‖shift z d - d‖ ≤ B := by
    rw [uIoc_of_le hh.1] at hz
    exact b z ⟨hz.1.le,hz.2.trans hh.2⟩
  rw [← e]
  simpa only [sub_zero,abs_of_nonneg hh.1,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const est

theorem consistency (p : Rate μ δ) (hr : δ ≤ r) (hu : Tangent u d)
    (b : ∀ z ∈ Icc (0:ℝ) r, ‖shift z d - d‖ ≤ B) :
    ‖generator μ u - d‖ ≤ B := by
  have im : Integrable (fun h => shift h u - u) μ := (shift_int μ u).sub (integrable_const u)
  have between : generator μ u - d =
      ∫ z, shift z u - u - z • d ∂μ := by
    rw [integral_sub im (p.first.smul_const d),integral_smul_const,p.unit,one_smul,
      generator_apply]
  have minor : ∀ᵐ z ∂μ, ‖shift z u - u - z • d‖ ≤ B * z := by
    filter_upwards [p.support] with z hz
    exact translation_error hu b ⟨hz.1,hz.2.trans hr⟩
  rw [between]
  apply le_trans (norm_integral_le_of_norm_le (p.first.const_mul B) minor)
  rw [integral_const_mul,p.unit,mul_one]

lemma commute (μ : Measure ℝ) [IsFiniteMeasure μ] (u : X) (t : ℝ) :
    generator μ (shift t u) = shift t (generator μ u) := by
  rw [generator_apply,generator_apply]
  change _ = (shift t).toContinuousLinearMap _
  rw [← (shift t).toContinuousLinearMap.integral_comp_comm
    (show Integrable (fun h => shift h u - u) μ from (shift_int μ u).sub (integrable_const u))]
  apply integral_congr_ae
  filter_upwards with h
  simp only [LinearIsometry.coe_toContinuousLinearMap,map_sub,shift_add,add_comm h t]

theorem smooth_error (p : Rate μ δ) (hr : δ ≤ r) (hu : Tangent u d)
    (b : ∀ z ∈ Icc (0:ℝ) r, ‖shift z d - d‖ ≤ B) (ht : 0 ≤ t) :
    ‖prop (generator μ) t u - shift t u‖ ≤ t * B := by
  have h : ∀ z ∈ Icc 0 t, ‖generator μ (orbit u z) - shift z d‖ ≤ B := by
    intro z _
    rw [orbit,commute,← map_sub,LinearIsometry.norm_map]
    exact consistency p hr hu b
  simpa only [orbit,shift_zero] using residual (v := orbit u) hu (continuous_shift d) ht h

end NonLocalLib.Application.T2.Upwind

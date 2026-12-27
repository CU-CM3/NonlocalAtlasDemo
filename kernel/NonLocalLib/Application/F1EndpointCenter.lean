module

public import NonLocalLib.Application.F1EndpointDeviation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replace the median by the integral mean
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}

open Region

theorem recenter (hf : Integrable f μ) (h : Measurable f) (hq : 1 ≤ q)
    (hi : Integrable (deviation q a f) μ) :
    Integrable (deviation q (∫ x, f x ∂μ) f) μ ∧
      (∫ x, deviation q (∫ y, f y ∂μ) f x ∂μ) ≤ 2^q*(∫ x, deviation q a f x ∂μ) := by
  let m := ∫ y, f y ∂μ
  let z := |m-a|^q
  have l : z ≤ ∫ x, deviation q a f x ∂μ :=
    NonLocalLib.Kernel.Oscillation.jensen hq hf a hi
  have u (x : X) : deviation q m f x ≤ (2:ℝ)^q/2*(deviation q a f x + z) := by
    have h₀ := split hq (f x) a m
    rw [abs_sub_comm a m] at h₀
    exact h₀
  have hb := (hi.add (integrable_const z)).const_mul ((2:ℝ)^q/2)
  have hm := hb.mono_nonneg (f := deviation q m f)
    (show Measurable (deviation q m f) by unfold deviation;fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) (.of_forall u)
  refine ⟨hm,(integral_mono hm hb u).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (integrable_const z),
    integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2^q by positivity)]

theorem double_power (g : Orders d s p) :
    ((2:ℝ)^critical d s p)^ratio d s p ≤ 4 := by
  rw [← Real.rpow_mul (by norm_num),critical,div_mul_cancel₀ _ g.gap.ne']
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g.less).trans_eq
    (by rw [Real.rpow_two];norm_num)

end NonLocalLib.Application.F1.Endpoint

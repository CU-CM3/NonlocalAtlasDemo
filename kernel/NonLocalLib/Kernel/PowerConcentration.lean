module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary concentration for a moving family of test functions

The probability density a y^(a-1) on (0,1) has mean a/(a+1).
An explicit first-moment estimate works even for tests depending on a.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PowerConcentration
open Real MeasureTheory Set Filter Topology

def weight (a y : ℝ) := a*y^(a-1)
def average (a : ℝ) (f : ℝ → ℝ) := ∫ y in (0:ℝ)..1, weight a y * f y

variable {a : ℝ} {f : ℝ → ℝ}

theorem finite (ha : 0 < a) : IntervalIntegrable (weight a) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).const_mul a

theorem mass (ha : 0 < a) : (∫ y in (0:ℝ)..1, weight a y) = 1 := by
  unfold weight
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < a-1)),
    sub_add_cancel,one_rpow,zero_rpow ha.ne']
  field_simp
  ring

theorem first (ha : 0 < a) :
    IntervalIntegrable (fun y => weight a y * y) volume 0 1 ∧
    (∫ y in (0:ℝ)..1, weight a y * y) = a/(a+1) := by
  refine ⟨(finite ha).mul_continuousOn continuousOn_id,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h : (fun y => weight a y * y) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun y => a*y^a) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [weight,mul_assoc]
    have r := rpow_add hy.1 (a-1) 1
    rw [sub_add_cancel, rpow_one] at r
    rw [← r]
  rw [integral_congr_ae h, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < a)), one_rpow, zero_rpow (by positivity : a+1 ≠ 0)]
  ring

theorem moment_bound (ha : 0 < a) (hf : ContinuousOn f (Icc 0 1))
    {c b k : ℝ} (h : ∀ y ∈ Ioc (0:ℝ) 1, |f y - c| ≤ b + k*y) :
    |average a f - c| ≤ b + k*(a/(a+1)) := by
  have hi := finite ha
  have hj := first ha
  have cf : ContinuousOn f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have t : (∫ y in (0:ℝ)..1, weight a y*c) = c := by
    rw [intervalIntegral.integral_mul_const, mass ha, one_mul]
  have upper : (∫ y in (0:ℝ)..1, b * weight a y + k * (weight a y * y)) =
      b + k*(a/(a+1)) := by
    rw [intervalIntegral.integral_add (hi.const_mul b) (hj.1.const_mul k),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mass ha,hj.2,mul_one]
  have z : average a f - c =
      ∫ y in (0:ℝ)..1, weight a y*f y - weight a y*c := by
    rw [intervalIntegral.integral_sub (hi.mul_continuousOn cf) (hi.mul_const c), t]
    rfl
  rw [z,← upper]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((hi.mul_continuousOn cf).sub (hi.mul_const c)).abs ((hi.const_mul b).add (hj.1.const_mul k))
  intro y hy
  have n : 0 ≤ weight a y := mul_nonneg ha.le (rpow_nonneg hy.1.le _)
  rw [← mul_sub, abs_mul, abs_of_nonneg n]
  exact (mul_le_mul_of_nonneg_left (h y ⟨hy.1,hy.2.le⟩) n).trans_eq (by ring)

/-- It suffices that the tests be bounded and eventually uniformly close
to the proposed trace on some right neighbourhood, for every tolerance. -/
theorem trace {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ta : Tendsto a atTop (𝓝 0))
    {F : ℕ → ℝ → ℝ} (hf : ∀ n, ContinuousOn (F n) (Icc 0 1))
    {c B : ℝ} (hb : 0 ≤ B) (bound : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1, |F n y-c| ≤ B)
    (near : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ Ioc (0:ℝ) δ, |F n y-c| ≤ ε) :
    Tendsto (fun n => average (a n) (F n)) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,close⟩ := near (ε/2) (half_pos hε)
  have small : Tendsto (fun n => B/δ * (a n/(a n+1))) atTop (𝓝 0) := by
    have r := (ta.div (ta.add_const 1) (by simp : (0:ℝ)+1 ≠ 0)).const_mul (B/δ)
    simpa using r
  filter_upwards [close,small.eventually (gt_mem_nhds (half_pos hε))] with n hn less
  rw [Real.dist_eq]
  have maj : ∀ y ∈ Ioc (0:ℝ) 1, |F n y - c| ≤ ε/2 + B/δ*y := by
    intro y hy
    rcases le_total y δ with h|h
    · exact (hn y ⟨hy.1,h⟩).trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hb hδ.le) hy.1.le))
    have l := mul_le_mul_of_nonneg_left h (div_nonneg hb hδ.le)
    rw [div_mul_cancel₀ B hδ.ne'] at l
    exact (bound n y hy).trans (l.trans (le_add_of_nonneg_left (half_pos hε).le))
  apply (moment_bound (ha n) (hf n) maj).trans_lt
  change B/δ * (a n/(a n+1)) < ε/2 at less
  linarith

end NonLocalLib.Kernel.PowerConcentration

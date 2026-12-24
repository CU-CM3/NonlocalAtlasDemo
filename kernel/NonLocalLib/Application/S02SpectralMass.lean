module

public import NonLocalLib.Application.S02Correlation
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Mass and the one-dimensional embedding

All sums over modes count negative as well as positive frequencies.
The H¹ cost will be integrated using the dissipation of mass.
No inverse inequality involving the cutoff is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

variable (s : Finset ℤ) (a : Coeff)

def absSum := ∑ n ∈ s, ‖a n‖
def gradient := ∑ n ∈ s, (n:ℝ)^2 * ‖a n‖^2
def weight (n : ℤ) := 1 + (n:ℝ)^6
def high := ∑ n ∈ s, weight n * ‖a n‖^2
def fourth := ∑ n ∈ s, (n:ℝ)^8 * ‖a n‖^2
def embed : ℝ := ∑' n : ℤ, 1 / (1 + (n:ℝ)^2)

theorem weight_pos (n : ℤ) : 0 < weight n := by unfold weight; positivity
theorem mass_nonneg : 0 ≤ mass s a := by unfold mass; positivity
theorem gradient_nonneg : 0 ≤ gradient s a := by unfold gradient; positivity
theorem high_nonneg : 0 ≤ high s a := by unfold high weight; positivity
theorem fourth_nonneg : 0 ≤ fourth s a := by unfold fourth; positivity
theorem embed_nonneg : 0 ≤ embed := tsum_nonneg fun _ => by positivity

theorem embed_finite : Summable fun n : ℤ => 1 / (1 + (n:ℝ)^2) := by
  have h0 : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    simp
  have h := h0.add
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ h
  intro n
  by_cases hz : n = 0
  · simp [hz]
  · simp only [ite_eq_right hz, zero_add]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hz))
      (by linarith)

theorem embed_bound : absSum s a ^ 2 ≤ embed * (mass s a + gradient s a) := by
  let w (n : ℤ) := Real.sqrt (1+(n:ℝ)^2)
  have hw (n : ℤ) : w n ^ 2 = 1+(n:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hp (n : ℤ) : w n ≠ 0 := by unfold w; positivity
  have id (n : ℤ) : (w n)⁻¹ * (w n * ‖a n‖) = ‖a n‖ :=
    inv_mul_cancel_left₀ (hp n) _
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => (w n)⁻¹)
    (fun n => w n * ‖a n‖)
  simp only [id, inv_pow, mul_pow, hw, add_mul, one_mul, Finset.sum_add_distrib] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (mass_nonneg s a) (gradient_nonneg s a))
  simpa only [one_div,embed] using embed_finite.sum_le_tsum s (fun n _ => by positivity)

theorem grad_high : mass s a + gradient s a ≤ 2 * high s a := by
  unfold mass gradient high
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  unfold weight
  rw [← one_add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases e : n = 0
  · norm_num [e]
  have h : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs e
  have k := pow_le_pow_right₀ h (by decide : 2 ≤ 6)
  rw [sq_abs, Even.pow_abs (by decide : Even 6)] at k
  linarith [show 0 ≤ (n:ℝ)^6 by positivity]

theorem sup_bound (x : AddCircle (2 * π)) :
    ‖polynomial s a x‖^2 ≤ 2 * embed * high s a := by
  have h : ‖polynomial s a x‖ ≤ absSum s a := by
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro n _
    simp [AddCircle.fourier_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  apply (embed_bound s a).trans
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (grad_high s a) embed_nonneg

theorem physical_mass : physicalNorm (load s a) ^ 2 = (2 * π) * mass s a := by
  rw [physicalNorm, mul_pow, Real.sq_sqrt (by positivity)]
  unfold load
  rw [Spectral.norm_sq orthogonal]
  rfl

theorem fourth_norm : ‖diag s biharmonic a‖ ^ 2 = fourth s a := by
  unfold diag Spectral.apply fourth
  rw [Spectral.norm_sq orthogonal]
  apply Finset.sum_congr rfl
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, biharmonic]
  ring

end NonLocalLib.Application.S02.Allen

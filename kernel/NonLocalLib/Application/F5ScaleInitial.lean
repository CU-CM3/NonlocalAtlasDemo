module

public import NonLocalLib.Application.F5ScaleHistory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full rescaled history at a translated point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


def firstC (l α : ℝ) := 2 + (4*(l+1))^(1+α)

theorem firstC_two (hl : 0 ≤ l) (α : ℝ) : 2 ≤ firstC l α :=
  le_add_of_nonneg_right (by positivity)

theorem automatic_width (ha : 0 < α) (h : k ≤ i) :
    (2:ℝ)^i ≤ amplitude α k * ((2:ℝ)^i)^(1+α) := by
  have hv := ratio_gt ha
  have hpow := pow_le_pow_right₀ hv.le h
  have hc : amplitude α k * (ratio α)^k = 1 := by
    rw [amplitude,ratio,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_pow,
      inv_mul_cancel₀ (by positivity)]
  have h₁ : 1 ≤ amplitude α k * (ratio α)^i :=
    hc.ge.trans (mul_le_mul_of_nonneg_left hpow (amp_pos _ _).le)
  rw [scale_ratio]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ)≤2^i)]

theorem start_size (ha : 0 < α) (hl : 0 ≤ l) (hB : 1 ≤ B) (hr : 1 ≤ R)
    (hi : (2:ℝ)^i ≤ 4*(l+1)*R) (k : ℕ) :
    amplitude α k * ((2:ℝ)^i)^(1+α) ≤
      size (firstC l α) α 1 (amplitude α k*B) R := by
  have hp : 0 < R := by linarith
  have h := Real.rpow_le_rpow (by positivity) hi (by linarith : 0 ≤ 1+α)
  rw [Real.mul_rpow (by positivity) hp.le] at h
  have hd := amp_pos α k
  apply (mul_le_mul_of_nonneg_left h hd.le).trans
  rw [size,div_one,← mul_assoc,mul_comm (amplitude α k)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left (by norm_num))
    (le_mul_of_one_le_right hd.le hB) hd.le (zero_le_two.trans (firstC_two hl _))) (by positivity)

theorem first_history (ha : 0 < α) (h : Rescaled E s α k)
    (hx : ‖x‖ ≤ l) (hB : 1 ≤ B) :
    History (ball 0 (2^k)) E x α (firstC l α) 1 (amplitude α k * B) := by
  intro R hr
  have hl := (norm_nonneg _).trans hx
  obtain ⟨i,hi,hj⟩ := choose_radius (l+R)
  have hi' : (2:ℝ)^i ≤ 4*(l+1)*R := by
    rw [max_eq_right (by linarith : 1 ≤ l+R)] at hj
    nlinarith only [hj,mul_nonneg hl (sub_nonneg.mpr hr)]
  have hb : ball x R ⊆ ball 0 ((2:ℝ)^i) := by
    intro y hy
    rw [mem_ball_zero_iff]
    have ht := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith [mem_ball.mp hy]
  obtain ⟨e,hu,hf⟩ := h.bounds i
  have h₁ := start_size ha hl hB hr hi' k
  refine ⟨e,hu,0,fun y hy ht => ?_,?_⟩
  · rw [sub_zero]
    exact (hf _ hy (mem_ball_zero_iff.mp (hb ht))).trans h₁
  rcases le_total i k with hik|hik
  · exact .inl (hb.trans (ball_subset_ball (pow_le_pow_right₀ (by norm_num) hik)))
  exact .inr ((by linarith : R ≤ (2:ℝ)^i).trans ((automatic_width ha hik).trans h₁))

theorem physical (h : Band E e α k x r b c) :
    Flat E x e r (amplitude α k*c) (amplitude α k*b) := by
  intro y hy ht
  have h₁ := h y hy ht
  rw [height,div_sub' (amp_pos α k).ne',abs_div,abs_of_pos (amp_pos α k),
    div_le_iff₀ (amp_pos α k)] at h₁
  simpa [mul_comm] using h₁

end NonLocalLib.Application.F5.FlatScale

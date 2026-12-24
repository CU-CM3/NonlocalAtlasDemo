module

public import NonLocalLib.Application.S15JumpPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · A bounded integral for the odd sine sums

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

A finite geometric identity writes the odd sine sum as an integral.
The numerator of the remainder admits both an absolute bound and a
bound by the integrable kernel. This controls the sums uniformly in
the distance to the jump.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def freq (j : ℕ) : ℝ := 2*j + 1

lemma freq_pos (j : ℕ) : 0 < freq j := by unfold freq; positivity
lemma freq_cast (j : ℕ) : freq j = ((2*j+1:ℕ):ℝ) := by unfold freq; push_cast; rfl

def wave (j : ℕ) (t : ℝ) : ℝ := sin (freq j * t)
def remainder (N : ℕ) (t r : ℝ) : ℝ :=
  wave N t - r^2 * sin ((freq N-2) * t)

def partialWave (N : ℕ) (t r : ℝ) := ∑ j ∈ Finset.range N, (r^2)^j * wave j t

lemma sine_steps (x t : ℝ) :
    sin ((x+2)*t) + sin ((x-2)*t) = 2 * cos (2*t) * sin (x*t) := by
  rw [add_mul,sub_mul,sin_add,sin_sub]
  ring

lemma sine_difference (x t : ℝ) :
    sin (x*t) - sin ((x-2)*t) = 2 * cos ((x-1)*t) * sin t := by
  rw [show x*t = (x-1)*t + t by ring, show (x-2)*t = (x-1)*t - t by ring,sin_add,sin_sub]
  ring

lemma geometric (N : ℕ) (t r : ℝ) :
    den t r * partialWave N t r =
      sin t * (1+r^2) - (r^2)^N * remainder N t r := by
  induction N with
  | zero =>
    norm_num [partialWave,remainder,wave,freq]
    ring
  | succ N ih =>
    have he : freq (N+1) = freq N + 2 := by unfold freq; push_cast; ring
    rw [partialWave, Finset.sum_range_succ, mul_add, ← partialWave, ih,
      den_formula, pow_succ (r^2) N, remainder, remainder, wave, wave, he, show freq N + 2 - 2 = freq N by ring]
    rw [show sin ((freq N+2)*t) = 2 * cos (2*t) * sin (freq N*t) -
      sin ((freq N-2)*t) from eq_sub_of_add_eq (sine_steps _ _)]
    ring

lemma abs_sin_multiple (n : ℕ) (t : ℝ) :
    |sin (n * t)| ≤ n * |sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hx := mul_le_of_le_one_right (abs_nonneg (sin (n*t))) (abs_cos_le_one t)
    have hy := mul_le_of_le_one_left (abs_nonneg (sin t)) (abs_cos_le_one (n*t))
    linarith

lemma wave_bound (N : ℕ) (t : ℝ) : |wave N t| ≤ freq N * |sin t| := by
  rw [wave, freq_cast]
  exact abs_sin_multiple _ _

lemma damping {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (N : ℕ) :
    x^N * (1-x) * freq N ≤ 2 := by
  have hs : (N+1:ℝ) * x^N ≤ ∑ i ∈ Finset.range (N+1), x^i := by
    calc
      _ = ∑ _i ∈ Finset.range (N+1), x^N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hx hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hg := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)
  rw [geom_sum_mul_neg] at hg
  have hn : 0 ≤ x^N * (1-x) := mul_nonneg (pow_nonneg hx _) (sub_nonneg.mpr hu)
  unfold freq
  nlinarith [pow_nonneg hx (N+1)]

lemma remainder_bound (N : ℕ) (t r : ℝ) (hr : r^2 ≤ 1) :
    |remainder N t r| ≤ 2 := by
  unfold remainder
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  have h := mul_le_of_le_one_right (sq_nonneg r) (abs_sin_le_one ((freq N-2)*t))
  unfold wave
  linarith [abs_sin_le_one (freq N*t)]

lemma remainder_uniform (N : ℕ) (t r : ℝ) (hr : r^2 ≤ 1) :
    |(r^2)^N * remainder N t r| ≤ 4 * |sin t| := by
  have h₁ : |(r^2)^N * (1-r^2) * wave N t| ≤ 2 * |sin t| := by
    have hp : 0 ≤ (r^2)^N * (1-r^2) :=
      mul_nonneg (pow_nonneg (sq_nonneg _) _) (sub_nonneg.mpr hr)
    rw [abs_mul, abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (wave_bound N t) hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (damping (sq_nonneg _) hr N) (abs_nonneg _)
  have h₂ : |(r^2)^(N+1) * (2*cos ((freq N-1)*t) * sin t)| ≤ 2 * |sin t| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) _), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (sq_nonneg _) hr)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)) (abs_nonneg _))
  have he : (r^2)^N * remainder N t r = (r^2)^N * (1-r^2) * wave N t +
      (r^2)^(N+1) * (2*cos ((freq N-1)*t) * sin t) := by
    rw [remainder,wave,← sine_difference,pow_succ (r^2) N]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma geometric_formula (ht : sin t ≠ 0) (N : ℕ) (r : ℝ) :
    partialWave N t r = kernel t r - (r^2)^N * remainder N t r / den t r := by
  rw [kernel, ← sub_div, eq_div_iff (den_pos ht r).ne',mul_comm]
  exact geometric N t r

lemma wave_uniform (ht : sin t ≠ 0) (N : ℕ) (r : ℝ) (hr : r^2 ≤ 1) :
    |partialWave N t r| ≤ 5 * |kernel t r| := by
  rw [geometric_formula ht]
  refine (abs_sub _ _).trans ?_
  have h : |(r^2)^N * remainder N t r / den t r| ≤ 4 * |kernel t r| := by
    rw [kernel,abs_div,abs_div,abs_of_pos (den_pos ht _),abs_mul (sin t) (1+r^2),
      abs_of_pos (by positivity : 0 < 1 + r^2),← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (den_pos ht _).le
    exact (remainder_uniform N t r hr).trans
      (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg r)))
        (by norm_num))
  linarith

lemma wave_limit (ht : sin t ≠ 0) (hr : r ∈ Ico (0:ℝ) 1) :
    Tendsto (fun N => partialWave N t r) atTop (𝓝 (kernel t r)) := by
  have hx : r^2 < 1 := pow_lt_one₀ hr.1 hr.2 (by decide)
  have hz : Tendsto (fun N => (r^2)^N * remainder N t r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (g := fun N => (r^2)^N * 2) (fun _ => abs_nonneg _) (fun N => ?_) ?_
    · dsimp only [Function.comp_apply]
      rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left (remainder_bound N _ _ hx.le)
        (pow_nonneg (sq_nonneg _) _)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hx).mul_const 2
  simp only [geometric_formula ht]
  simpa using (tendsto_const_nhds (x := kernel t r)).sub (hz.div_const (den t r))

#print axioms wave_uniform
#print axioms wave_limit

end NonLocalLib.Application.S15.FourierJump

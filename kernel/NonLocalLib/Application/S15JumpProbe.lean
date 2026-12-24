module

public import NonLocalLib.Application.S15JumpSource
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · A lower bound at the Gibbs overshoot

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

Evaluate the partial Fourier series at π/(2N) from the jump. Exact
finite sums and a global sine-series bound give a rational overshoot
independent of the number of retained odd frequencies.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def probe (N : ℕ) : ℝ := π / (2*N)

lemma pi_square : π^2 ≤ (10:ℝ) := by
  have hp := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma cubic_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π) :
    x * (9/10 - 7/60 * x^2) ≤ sin x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  have hn := (pow_le_pow_left₀ hp.le hu 2).trans pi_square
  have hs := Real.sum_lt_sin_of_pos hp (n := 4) (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at hs
  have h₁ : 0 ≤ x^5 * (10 - x^2) := mul_nonneg (by positivity) (sub_nonneg.mpr hn)
  have h₂ : 0 ≤ x * (x^2 - 4)^2 := mul_nonneg hp.le (sq_nonneg _)
  have h₃ : 0 ≤ x^5 := by positivity
  linarith

lemma odd_squares (N : ℕ) :
    ∑ j ∈ Finset.range N, freq j ^ 2 = (N:ℝ) * (4*N^2 - 1) / 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,freq]
    push_cast
    ring

lemma probe_mem (hN : 0 < N) : probe N ∈ Ioo 0 π := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [probe]
  exact ⟨by positivity,div_lt_self pi_pos (by linarith)⟩

lemma probe_limit : Tendsto probe atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact h.const_div_atTop π

lemma probe_range (hN : 0 < N) {j : ℕ} (hj : j ∈ Finset.range N) :
    freq j * probe N ≤ π := by
  have hj' : (j:ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [probe,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*(N:ℝ)),mul_comm (freq j)]
  exact mul_le_mul_of_nonneg_left (by unfold freq; linarith) pi_pos.le

lemma probe_mode (hN : 0 < N) {j : ℕ} (hj : j ∈ Finset.range N) :
    (4/π * probe N) * (9/10 - (7/60 * (probe N)^2) * (freq j)^2) ≤
      sourceMode j (probe N) := by
  have hs := cubic_lower (mul_nonneg (freq_pos j).le (probe_mem hN).1.le) (probe_range hN hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (freq_pos j).le)
    (show 0 ≤ 4/π by positivity))
  have hp := freq_pos j
  apply le_of_eq
  field_simp

lemma phase_square_bound (hN : 0 < N) :
    probe N ^ 2 * (∑ j ∈ Finset.range N, freq j ^ 2) ≤ (10/3)*(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [odd_squares,probe]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right pi_square (sq_nonneg (N:ℝ)),sq_nonneg π]

/-- The sign series overshoots its right value by at least 1/45,
even though it converges to the sign at each fixed point. -/
theorem source_overshoot (hN : 0 < N) : 46/45 ≤ source N (probe N) := by
  refine le_trans ?_ (Finset.sum_le_sum (fun j hj => probe_mode hN (j := j) hj))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 4/π * probe N = 2 / N := by unfold probe; field_simp; norm_num
  rw [he,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith [phase_square_bound hN]

#print axioms source_overshoot

end NonLocalLib.Application.S15.FourierJump

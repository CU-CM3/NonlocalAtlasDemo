module

public import NonLocalLib.Kernel.GaussianMixtureTransform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A Fourier loss with no finite quadratic coefficient

At each fixed width the normalized loss is eventually at least half
the common contribution. Any finite initial group of widths gives a
lower bound for the full series.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.GaussianPacket

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Real Module
open scoped FourierTransform

theorem drop_bound (n : ℕ) (c x : ℝ) : drop n c x ≤ c * x ^ 2 := by
  have hw := weight_pos n
  let s := c * width n ^ 2 * x ^ 2
  have hs : 1 - exp (-s) ≤ s := by linarith only [add_one_le_exp (-s)]
  refine (mul_le_mul_of_nonneg_left hs hw.le).trans_eq ?_
  unfold s
  calc
    _ = weight n * width n ^ 2 * (c * x ^ 2) := by ring
    _ = _ := by rw [balance,one_mul]

theorem small_loss {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    s/2 ≤ 1 - exp (-s) := by
  have hw : exp (-s) ≤ 1/(1+s) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [add_one_le_exp s])
  apply le_trans _ (sub_le_sub_left hw 1)
  rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < 1+s)]
  nlinarith

theorem eventually_lower (n : ℕ) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), rate / 2 * x ^ 2 ≤ drop n rate x := by
  have h : Tendsto (fun x : ℝ => rate * width n ^ 2 * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => rate * width n ^ 2 * x ^ 2)
      by fun_prop).continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0) |>.tendsto
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with x hx
  have hc := rate_pos
  have hs := small_loss (show 0 ≤ rate * width n ^ 2 * x ^ 2 by positivity) hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (weight_pos n).le)
  calc
    _ = weight n * width n ^ 2 * (rate / 2 * x ^ 2) := by rw [balance,one_mul]
    _ = _ := by ring

theorem infinite_quadratic :
    Tendsto (fun x : ℝ => angularDrop x / x ^ 2) (𝓝[≠] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have hc := rate_pos
  have hm := mass_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (b * mass / (rate/2))
  have hn := (div_lt_iff₀ (half_pos hc)).mp hN
  have hs : ∀ᶠ x in 𝓝[≠] (0:ℝ), ∀ n ∈ Finset.range N, rate / 2 * x ^ 2 ≤ drop n rate x :=
    (eventually_all_finset _).mpr (fun n _ => eventually_lower n)
  filter_upwards [self_mem_nhdsWithin,hs] with x hx he
  have hx' : x ≠ 0 := hx
  have hl := (Finset.sum_le_sum he).trans
    ((drops hc x).sum_le_tsum (Finset.range N) (fun n _ => drop_pos hc x n))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
  rw [loss_eq,le_div_iff₀ (sq_pos_of_ne_zero hx'),le_inv_mul_iff₀ hm]
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right hn.le (sq_nonneg x)]) hl

end NonLocalLib.Kernel.GaussianPacket

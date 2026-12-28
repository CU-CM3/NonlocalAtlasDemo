module

public import NonLocalLib.Application.E7FifthChain32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A twice differentiable upper-level test

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The cubic positive part has vanishing first and second derivatives
at the threshold. This permits a maximum estimate with no sign
assumption on the pressure transport by itself.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

def excess (L x : ℝ) := max (x-L) 0

theorem excess_power (L x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => excess L y^(n+2))
      (((n+2:ℕ):ℝ)*excess L x^(n+1)) x := by
  rcases lt_trichotomy x L with hx|rfl|hx
  · have hz : excess L x = 0 := max_eq_right (sub_nonpos.mpr hx.le)
    rw [hz,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [excess,max_eq_right (sub_nonpos.mpr hy.le),zero_pow (by omega : n+2 ≠ 0)]
  · have hh : Continuous (fun y => excess x y^(n+1)) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow _
    have hz : excess x x = 0 := by simp [excess]
    rw [hz,zero_pow (by omega : n+1 ≠ 0),mul_zero,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun y => excess x y^(n+1)) (𝓝[≠] x) (𝓝 (excess x x^(n+1))) :=
      (hh.tendsto x).mono_left nhdsWithin_le_nhds
    rw [hz,zero_pow (by omega : n+1 ≠ 0)] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ x := hy
    rw [slope_def_field,hz,zero_pow (by omega : n+2 ≠ 0),sub_zero]
    rcases hne.lt_or_gt with h|h
    · simp [excess,max_eq_right (sub_nonpos.mpr h.le)]
    rw [excess,max_eq_left (sub_nonneg.mpr h.le),eq_div_iff (sub_ne_zero.mpr hne),pow_succ _ (n+1)]
  · rw [excess,max_eq_left (sub_nonneg.mpr hx.le)]
    have h := ((hasDerivAt_id' x).sub_const L).pow (n+2)
    simp only [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [excess,max_eq_left (sub_nonneg.mpr hy.le)]
    rfl

def cap (L x : ℝ) := excess L x^3
def cap' (L x : ℝ) := 3 * excess L x^2
def cap'' (L x : ℝ) := 6 * excess L x

theorem peak (B : ℝ) (hL : 0 ≤ L) : Law B (cap L) (cap' L) (cap'' L) := by
  refine ⟨by simp [cap,excess,max_eq_right (neg_nonpos.mpr hL)],fun x _ => ?_,
    fun x _ => ?_,?_,?_⟩
  · simpa [cap,cap'] using! excess_power L x 1
  · have h := (excess_power L x 0).const_mul 3
    norm_num [cap',cap''] at h ⊢
    rw [show 6 * excess L x = 3 * (2 * excess L x) by ring]
    exact h
  · unfold cap'' excess
    fun_prop
  unfold cap' excess
  fun_prop

end Entropy

end NonLocalLib.Application.E7Fifth

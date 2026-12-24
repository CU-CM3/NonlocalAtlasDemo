module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E7 · Global continuation and compact supports

Caffarelli and Vázquez, arXiv:1001.0410v2, PDF pp. 18–19 and
21–24. The radial barrier is truncated at its moving front.
-/

public section
namespace NonLocalLib.Application.E7Barriers
open Real Filter Topology Metric

-- claim: E7-t4-4@1
/-- The successive local validity times after (4.19) cover every
finite time. Here a = log A, b is the fixed log-amplitude increment
and c the time prefactor. The tail estimate giving these times and
the restart of the comparison argument are assumed. -/
theorem continuation {a b c N q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hN : 0 < N) (hq : N < q) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, c/(a+b*(i:ℝ))^(N/q)) atTop atTop := by
  have hq₀ := hN.trans hq
  have he : N/q ≤ 1 := (div_le_one hq₀).mpr hq.le
  have hd : 0 < c/(a+b)^(N/q) := by positivity
  have h := tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hd
  refine tendsto_atTop_mono (fun n => ?_) h
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₀ : 0 ≤ (i:ℝ) := by positivity
  have hi : (a+b*(i:ℝ))^(N/q) ≤ (a+b)^(N/q) * ((i:ℝ)+1) := by
    calc
      _ ≤ ((a+b)*((i:ℝ)+1))^(N/q) :=
        rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ ≤ _ := by
        rw [mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((rpow_le_rpow_of_exponent_le (show 1 ≤ (i:ℝ)+1 by linarith) he).trans
            (rpow_one _).le) (by positivity)
  rw [div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left hc.le (by positivity) hi

#print axioms continuation

-- claim: E7-t5-1@1
/-- The positive floor in the comparison estimate can be removed
along any vanishing sequence. A truncated parabolic barrier then
gives support in the closed moving ball on any proper normed space.
The comparison estimate itself and construction of the solution
are not part of this result. -/
theorem compact_front {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {u : X → ℝ} {b C t a : ℝ} {ε : ℕ → ℝ}
    (hn : ∀ x, 0 ≤ u x)
    (he : Tendsto ε atTop (𝓝 0))
    (hb : ∀ i x, u x ≤ a * max (b+C*t-‖x‖) 0 ^ 2 + ε i) :
    tsupport u ⊆ closedBall (0 : X) (b+C*t) ∧ HasCompactSupport u := by
  have h : Function.support u ⊆ closedBall (0 : X) (b+C*t) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! hg
    have hs : u x ≤ 0 := by
      apply ge_of_tendsto he
      refine Eventually.of_forall fun i => ?_
      simpa only [max_eq_right (sub_nonpos.mpr hg.le), zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_add] using hb i x
    exact hx (hs.antisymm (hn x))
  have h' : tsupport u ⊆ closedBall (0 : X) (b+C*t) := closure_minimal h isClosed_closedBall
  exact ⟨h', (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport u) h'⟩

#print axioms compact_front

/-- Velocity rescaling for the same comparison. A normalized wave
has physical speed C₀ L B^(1−2s) with B = (a/L)^(1/2). -/
theorem front_speed {L a : ℝ} (C₀ s : ℝ) (hL : 0 < L) (ha : 0 < a) :
    C₀ * L * ((a/L)^(1/2 : ℝ))^(1-2*s) = C₀ * L^(1/2+s) * a^(1/2-s) := by
  have E : (1/2 : ℝ) * (1-2*s) = 1/2-s := by ring
  rw [← rpow_mul (by positivity), E, div_rpow ha.le hL.le]
  have H : 1/2 + s = 1 - (1/2 - s) := by ring
  conv_rhs => rw [H, rpow_sub hL, rpow_one]
  ring

#print axioms front_speed

end NonLocalLib.Application.E7Barriers

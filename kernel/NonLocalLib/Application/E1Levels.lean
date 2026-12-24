module

public import NonLocalLib.Kernel.EGHLevelIteration
public import NonLocalLib.Kernel.ImplicitEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Limiting truncations and the variational implication

Di Castro, Kuusi and Palatucci, Ann. IHP 33 (2016), PDF pp. 3, 6,
15–17. For the subsolution take μ to be volume on the smaller ball.
-/

public section
namespace NonLocalLib.Application.E1Levels
open MeasureTheory Filter Topology Real NonLocalLib.Kernel.LevelIteration
open NonLocalLib.Kernel.ImplicitFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: E1-t1-1@1
/-- From the normalized level recurrence after (4.9) and a bound
on the limiting truncation on the inner ball, obtain an a.e. upper
bound. The initial smallness and choice of geometric barrier are
explicit. The Sobolev and tail estimates giving the recurrence
and the derivation of the level k are not proved here. -/
theorem level_bound {Y : ℕ → ℝ} {A C b q β p k : ℝ} {u : X → ℝ}
    (hp : 0 < p) (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hq : 0 < q) (hq1 : q < 1) (hg : 0 < β)
    (gain : b * q^β ≤ 1) (small : C * A^β ≤ q)
    (hn : ∀ n, 0 ≤ Y n) (h0 : Y 0 ≤ A)
    (hstep : ∀ n, Y (n+1) ≤ C * b^n * Y n * (Y n)^β)
    (hi : Integrable (fun x => max (u x - k) 0 ^ p) μ)
    (inner : ∀ n, (∫ x, max (u x - k) 0 ^ p ∂μ) ≤ (Y n)^p) :
    ∀ᵐ x ∂μ, u x ≤ k := by
  have ht := (superlinear ha hc hb hq hq1 hg gain small hn h0 hstep).2
  have lim := ht.rpow_const (p := p) (Or.inr hp.le)
  rw [zero_rpow hp.ne'] at lim
  have pos : ∀ᵐ x ∂μ, 0 ≤ max (u x - k) 0 ^ p :=
    Eventually.of_forall fun _ => rpow_nonneg (le_max_right _ _) _
  have z := le_antisymm (ge_of_tendsto lim (Eventually.of_forall inner))
    (integral_nonneg_of_ae pos)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae pos hi).mp z] with x h
  by_contra! hx
  exact (rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr hx)) p).ne' h

#print axioms level_bound

-- claim: E1-t1-2@1
/-- Control the larger-scale annuli in the oscillation induction.
The exponent gap sp−α(p−1) turns the annular sum into a strictly
contracting geometric series with a radius-independent bound. The
logarithmic estimate and improvement of oscillation remain separate. -/
theorem annuli {δ α s p M : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hp : 1 < p) (ha : α < s*p/(p-1)) (hm : 0 ≤ M)
    (n : ℕ) (a : ℕ → ℝ)
    (h : ∀ k < n, a k ≤ M * δ ^ ((s*p - α*(p-1)) * (k:ℝ))) :
    (∑ k ∈ Finset.range n, a k) ≤ M / (1 - δ ^ (s*p - α*(p-1))) := by
  have gap := sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hp)).mp ha)
  let r := δ ^ (s*p - α*(p-1))
  have hr : r < 1 := rpow_lt_one hd.le hd' gap
  have h0 : 0 ≤ r := rpow_nonneg hd.le _
  have aux : (∑ k ∈ Finset.range n, a k) ≤ M * ∑ k ∈ Finset.range n, r^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => by
      simpa only [r, rpow_mul_natCast hd.le] using h k (Finset.mem_range.mp hk)
  refine aux.trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hr), mul_assoc]
  have geom := geom_sum_mul r n
  have small : (∑ k ∈ Finset.range n, r^k) * (1-r) ≤ 1 := by
    linarith [pow_nonneg h0 n]
  exact mul_le_of_le_one_right hm small

#print axioms annuli

-- claim: E1-t2-3@1
/-- Weak solution implies minimization for p = m+1 > 1. Use the
measure on pairs weighted by K, take u and v to be the edge
differences of the solution and competitor. Integrate the supporting
line inequality against the weak test v−u. No assertion is made
at p = 1 or about existence. -/
theorem minimizes {m : ℝ} (hm : 0 < m) {u v : X → ℝ}
    (hu : Integrable (fun x => potential m (u x)) μ)
    (hv : Integrable (fun x => potential m (v x)) μ)
    (hw : Integrable (fun x => (u x - v x) * pressure m (u x)) μ)
    (test : (∫ x, (u x - v x) * pressure m (u x) ∂μ) = 0) :
    (∫ x, potential m (u x) ∂μ) ≤ ∫ x, potential m (v x) ∂μ := by
  rw [← sub_nonpos, ← integral_sub hu hv, ← test]
  exact integral_mono (hu.sub hv) hw (fun x => support hm _ _)

#print axioms minimizes

end NonLocalLib.Application.E1Levels

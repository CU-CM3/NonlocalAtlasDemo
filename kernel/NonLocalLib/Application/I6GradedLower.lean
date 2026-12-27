module

public import NonLocalLib.Application.I6GradedDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar energy inequality on every comparison partition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}


def green (s m Y a b u v q x : ℝ) :=
  -(2 * q * segment a b u v x - q^2 * value s m Y x) * current s m Y x

def remainder (s m Y a b u v q x : ℝ) :=
  x^(1-2*s) * (m * (segment a b u v x - q * value s m Y x)^2 +
      ((v-u)/(b-a) - q * slope s m Y x)^2)

theorem green_deriv (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : 0 < y)
    (Y a b u v q : ℝ) :
    HasDerivAt (green s m Y a b u v q)
      (cost s m a b u v y - remainder s m Y a b u v q y) y := by
  have h : HasDerivAt (value s m Y) (slope s m Y y) y := value_slope hs hm hy
  unfold green
  convert ((((segment_deriv a b u v y).const_mul (2*q)).sub
    (h.const_mul (q^2))).neg.mul (current_slope hs hm hy)) using 1
  unfold cost remainder
  simp only [Pi.neg_apply,Pi.sub_apply]
  linear_combination (2*q*((v-u)/(b-a)) - q^2*slope s m Y y) * flux_cancel hy s m Y

def edge (s m Y q x u : ℝ) := -(2*q*u - q^2 * value s m Y x) * current s m Y x

theorem green_bound (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Y) (u v q : ℝ) :
    edge s m Y q b v - edge s m Y q a u ≤ work s m a b u v := by
  have cc := Icc_subset_Icc ha hb
  have hY := ha.trans (hab.le.trans hb)
  have hc : ContinuousOn (green s m Y a b u v q) (Icc a b) := by
    have ht : ContinuousOn (segment a b u v) (Icc a b) :=
      fun x _ => (segment_deriv a b u v x).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul ht).sub (continuousOn_const.mul
      ((value_cont hs hm hY).mono cc))).neg.mul ((current_cont hs hm hY).mono cc)
  have hi : IntegrableOn (cost s m a b u v) (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (work_integrable hs _ _ _ _ _)
  have le (x : ℝ) (hx : x ∈ Ioo a b) :
      cost s m a b u v x - remainder s m Y a b u v q x ≤ cost s m a b u v x := by
    apply sub_le_self
    unfold remainder
    have := ha.trans_lt hx.1
    positivity
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab.le hc
    (fun x hx => (green_deriv hs hm (ha.trans_lt hx.1) Y a b u v q).hasDerivWithinAt) hi le
  unfold green at h
  rw [segment_left,segment_right hab] at h
  exact h

theorem scalar_trace (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 0 < γ) (hM : 0 < M) (q : ℝ) {w : ℕ → ℝ} (hw : w M = 0) :
    2*q*w 0 - energySum s m Y γ M w / constant s ≤ q^2 * value s m Y 0 := by
  let F (k : ℕ) := edge s m Y q (level Y γ M k) (w k)
  have h : ∑ k ∈ Finset.range M, (F (k+1) - F k) ≤ energySum s m Y γ M w := by
    apply Finset.sum_le_sum
    intro k hk
    exact green_bound hs hm (level_range hY hg hM (Finset.mem_range.mp hk).le).1
      (level_strict hY hg hM (Nat.lt_succ_self k))
      (level_range hY hg hM (Finset.mem_range.mp hk)).2 _ _ _
  rw [Finset.sum_range_sub] at h
  unfold F edge at h
  rw [level_top hM,hw,value_top,mul_zero,mul_zero,sub_self,neg_zero,zero_mul,zero_sub,neg_mul,
    neg_neg,level_zero hg,current_bottom hs hm hY.le] at h
  exact sub_le_comm.mp ((le_div_iff₀ (constant_pos hs)).mpr h)

#print axioms scalar_trace

end NonLocalLib.Application.I6.Graded

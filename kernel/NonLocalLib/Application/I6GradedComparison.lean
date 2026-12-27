module

public import NonLocalLib.Application.I6GradedGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact comparison identity for an affine trial function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def comparison (s m Y a b u v K x : ℝ) :=
  -(2 * segment a b u v x - value s m Y x) * current s m Y x + K * x

def loss (s m Y a b u v x : ℝ) :=
  x^(1-2*s) * (m * (segment a b u v x - value s m Y x)^2 +
      ((v-u)/(b-a) - slope s m Y x)^2)

theorem flux_cancel (hy : 0 < y) (s m Y : ℝ) :
    y^(1-2*s) * slope s m Y y = -current s m Y y := by
  rw [slope,mul_neg,← mul_assoc,← Real.rpow_add hy,show 1-2*s+(2*s-1)=0 by ring,
    Real.rpow_zero,one_mul]

theorem compare_deriv (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : 0 < y)
    (Y a b u v K : ℝ) :
    HasDerivAt (comparison s m Y a b u v K)
      (cost s m a b u v y - loss s m Y a b u v y + K) y := by
  have h : HasDerivAt (value s m Y) (slope s m Y y) y := value_slope hs hm hy
  unfold comparison
  convert (((((segment_deriv a b u v y).const_mul 2).sub h).neg.mul
    (current_slope hs hm hy)).add ((hasDerivAt_id' y).const_mul K)) using 1
  unfold cost loss
  simp only [Pi.neg_apply,Pi.sub_apply]
  linear_combination (2*((v-u)/(b-a)) - slope s m Y y) * flux_cancel hy s m Y

theorem compare_work (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Y) {K : ℝ}
    (hK : ∀ x ∈ Ioo a b, loss s m Y a b (value s m Y a) (value s m Y b) x ≤ K) :
    work s m a b (value s m Y a) (value s m Y b) ≤
      value s m Y a * current s m Y a - value s m Y b * current s m Y b + K * (b-a) := by
  let u := value s m Y a
  let v := value s m Y b
  have cc := Icc_subset_Icc ha.le hb
  have hY := ha.le.trans (hab.le.trans hb)
  have hc : ContinuousOn (comparison s m Y a b u v K) (Icc a b) := by
    have ht : ContinuousOn (segment a b u v) (Icc a b) :=
      fun x _ => (segment_deriv a b u v x).continuousAt.continuousWithinAt
    exact (((continuousOn_const.mul ht).sub ((value_cont hs hm hY).mono cc)).neg.mul
      ((current_cont hs hm hY).mono cc)).add (continuousOn_const.mul continuousOn_id)
  have hi : IntegrableOn (cost s m a b u v) (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (work_integrable hs _ _ _ _ _)
  apply (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hc
    (fun x hx => (compare_deriv hs hm (ha.trans hx.1) Y a b u v K).hasDerivWithinAt) hi
    (fun x hx => by exact sub_le_iff_le_add.mp ((sub_le_sub_iff_left _).mpr (hK x hx)))).trans_eq
  unfold comparison u v
  rw [segment_left,segment_right hab]
  ring

end NonLocalLib.Application.I6.Graded

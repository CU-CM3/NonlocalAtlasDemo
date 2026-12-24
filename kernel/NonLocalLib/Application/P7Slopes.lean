module

public import NonLocalLib.Application.P7
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonLocalLib.Application.P7.Fracture

/-!
# P7 · Uniform estimates for (6)

The three clipped increments cover disjoint portions of a segment.
Using that fact before adding the slope bounds gives a maximum in place
of a sum, including when the upper elastic threshold is zero.
-/

def modulus (s : Thresholds) :=
  max 1 (max (|s.b| / (s.b-s.a)) (|s.c| / (s.d-s.c)))

def cap (s : Thresholds) := max |s.b| |s.c|

private theorem clips {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) (x : ℝ) :
    clip a b x + clip b c x = clip a c x + b := by
  unfold clip
  rcases le_total x b with l|l
  · rw [min_eq_left l, min_eq_left (l.trans k),max_eq_left l]
  rw [min_eq_right l,max_eq_right h,max_eq_right (le_min l k),
    max_eq_right (le_min (h.trans l) (h.trans k)),add_comm]

private theorem inc {x y : ℝ} (h : x ≤ y) (a b : ℝ) : clip a b x ≤ clip a b y :=
  max_le_max le_rfl (min_le_min h le_rfl)

private theorem portion {a b z L x y : ℝ} (h : a < b) (e : |z|/(b-a) ≤ L)
    (j : x ≤ y) :
    |z*ramp a b y-z*ramp a b x| ≤ L * (clip a b y - clip a b x) := by
  have h' := inc j a b
  rw [← mul_sub,ramp,ramp,← sub_div,sub_sub_sub_cancel_right,abs_mul,abs_div,
    abs_of_pos (sub_pos.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h'))

private theorem difference (s : Thresholds) {x y : ℝ} (j : x ≤ y) :
    |s.force y-s.force x| ≤ modulus s * |y-x| := by
  have l : 1 ≤ modulus s := le_max_left _ _
  have a := portion s.compression
    (show |s.b|/(s.b-s.a) ≤ modulus s from (le_max_left _ _).trans (le_max_right _ _)) j
  have b := portion s.failure
    (show |s.c|/(s.d-s.c) ≤ modulus s from (le_max_right _ _).trans (le_max_right _ _)) j
  have m : |clip s.b s.c y-clip s.b s.c x| ≤
      modulus s * (clip s.b s.c y-clip s.b s.c x) := by
    have h := sub_nonneg.mpr (inc j s.b s.c)
    rw [abs_of_nonneg h]
    exact le_mul_of_one_le_left h l
  unfold Thresholds.force
  rw [sub_sub_sub_comm,add_sub_add_comm,sub_sub_sub_cancel_right]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add a m)) b).trans ?_)
  have e (z : ℝ) : clip s.a s.b z + clip s.b s.c z + clip s.c s.d z =
      clip s.a s.d z + s.b + s.c := by
    rw [clips s.compression.le s.middle.le z]
    linarith only [clips (s.compression.le.trans s.middle.le) s.failure.le z]
  have q := (le_abs_self (clip s.a s.d y - clip s.a s.d x)).trans (clip_change _ _ _ _)
  rw [← mul_add,← mul_add, ← add_sub_add_comm, ← add_sub_add_comm,e,e,
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact mul_le_mul_of_nonneg_left q (zero_le_one.trans l)

theorem rangeForce (s : Thresholds) (x : ℝ) : |s.force x| ≤ cap s := by
  rw [s.force_eq]
  have p := s.compression
  have q := s.failure
  have j : 0 ≤ cap s := (abs_nonneg s.b).trans (le_max_left _ _)
  split
  · simpa using j
  next ha =>
    split
    next hb =>
      have l : 0 ≤ (x-s.a)/(s.b-s.a) :=
        div_nonneg (sub_nonneg.mpr (not_le.mp ha).le) (sub_nonneg.mpr p.le)
      rw [abs_mul,abs_of_nonneg l]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (sub_pos.mpr p)).mpr
        (sub_le_sub hb.le le_rfl))).trans (le_max_left _ _)
    next hb =>
      split
      next hc =>
        exact abs_le.mpr ⟨(neg_le.mpr
          ((neg_le_abs s.b).trans (le_max_left _ _))).trans (le_of_not_gt hb),
          hc.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      next hc =>
        split
        next hd =>
          have l := div_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr q.le)
          rw [abs_mul,abs_of_nonneg l]
          exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (sub_pos.mpr q)).mpr
            (sub_le_sub le_rfl (not_le.mp hc).le))).trans (le_max_right _ _)
        simpa using j

-- claim: P7-result-2@1
/-- Proposition 1, p. 201. Both laws are bounded and Lipschitz on the
full stretch interval, with constants given by the largest absolute
slope of any affine piece. The formulas include x = -1. -/
theorem regularity (s : Thresholds) :
    (∀ x, |s.force x| ≤ cap s) ∧
    (∀ x, s.damage x ∈ Icc (0:ℝ) 1) ∧
    LipschitzWith ⟨modulus s,zero_le_one.trans (le_max_left _ _)⟩ s.force ∧
    LipschitzWith ⟨s.loss,s.loss_pos.le⟩ s.damage := by
  refine ⟨rangeForce s,s.damage_bounds, LipschitzWith.of_dist_le_mul ?_,
    LipschitzWith.of_dist_le_mul ?_⟩
  · intro x y
    simp only [Real.dist_eq]
    rcases le_total y x with h|h
    · exact difference s h
    rw [abs_sub_comm,abs_sub_comm x]
    exact difference s h
  intro x y
  simpa only [Real.dist_eq] using! s.damage_change x y

#print axioms regularity

end NonLocalLib.Application.P7.Fracture

end

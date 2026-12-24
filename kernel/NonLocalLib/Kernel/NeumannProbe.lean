module

public import NonLocalLib.Kernel.Horizon
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probes for the one-dimensional Neumann problem

Centering a smooth right-hand side and integrating twice produces a
test whose derivative vanishes at both endpoints. Pairing the two
signs of a displacement cancels the linear part in the interior.
At either excluded endpoint the derivative is small enough to
recover a uniform quadratic estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.Neumann

local notation "J" => Ioo (0 : ℝ) 1

def center (q : ℝ → ℝ) (x : ℝ) := q x - ∫ y in J, q y

def slope (q : ℝ → ℝ) (x : ℝ) := -∫ y in (0 : ℝ)..x, center q y

def probe (q : ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..x, slope q y

def edge (q : ℝ → ℝ) (x s : ℝ) :=
  if x + s ∈ J then probe q x - probe q (x + s) else 0

def pair (q : ℝ → ℝ) (x s : ℝ) := edge q x s + edge q x (-s)

structure Bounds (q : ℝ → ℝ) (M : ℝ) : Prop where
  cont : Continuous q
  pos : 0 ≤ M
  bounded : ∀ x, |center q x| ≤ M
  lip : ∀ x y, |center q y - center q x| ≤ M * |y - x|

variable {q : ℝ → ℝ} {M x s R : ℝ}

theorem center_continuous (hq : Continuous q) : Continuous (center q) :=
  hq.sub continuous_const

private theorem antiderivative (hq : Continuous q) (x : ℝ) :
    HasDerivAt (fun b => ∫ y in (0 : ℝ)..b, q y) (q x) x :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 x)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

theorem slope_deriv (hq : Continuous q) (x : ℝ) :
    HasDerivAt (slope q) (-center q x) x :=
  (antiderivative (center_continuous hq) x).neg

theorem slope_continuous (hq : Continuous q) : Continuous (slope q) :=
  continuous_iff_continuousAt.mpr fun x => (slope_deriv hq x).continuousAt

theorem probe_deriv (hq : Continuous q) (x : ℝ) :
    HasDerivAt (probe q) (slope q x) x :=
  antiderivative (slope_continuous hq) x

theorem probe_continuous (hq : Continuous q) : Continuous (probe q) :=
  continuous_iff_continuousAt.mpr fun x => (probe_deriv hq x).continuousAt

theorem zero_mean (hq : Continuous q) : (∫ x in J, center q x) = 0 := by
  unfold center
  have hi : IntegrableOn q J := hq.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hi (integrable_const _), setIntegral_const]
  simp [Measure.real, Real.volume_Ioo]

theorem endpoints (hq : Continuous q) : slope q 0 = 0 ∧ slope q 1 = 0 := by
  refine ⟨by simp [slope], ?_⟩
  rw [slope, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, zero_mean hq, neg_zero]

private theorem oscillation {f g : ℝ → ℝ} {C y : ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (bound : ∀ t, |t - x| ≤ R → |g t| ≤ C)
    (near : |y - x| ≤ R) : |f y - f x| ≤ C * |y - x| := by
  have r := (abs_nonneg _).trans near
  have upper (t) (ht : t ∈ closedBall x R) : ‖g t‖ ≤ C := by
    rw [mem_closedBall, Real.dist_eq] at ht
    rw [Real.norm_eq_abs]
    exact bound t ht
  have hy : y ∈ closedBall x R := by rwa [mem_closedBall, Real.dist_eq]
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall x R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (d t).hasDerivWithinAt) upper (mem_closedBall_self r) hy

theorem bounds (smooth : ContDiff ℝ ∞ q) (support : HasCompactSupport q) :
    ∃ M, Bounds q M := by
  obtain ⟨A, pos, derivatives⟩ := support.exists_bound_iteratedFDeriv smooth 1
  let M := A + |∫ y in J, q y|
  have le : A ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨M, smooth.continuous, pos.trans le, ?_, ?_⟩
  · intro x
    apply (abs_sub _ _).trans
    have h := derivatives 0 (by decide) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact add_le_add_left h _
  · intro x y
    unfold center
    rw [sub_sub_sub_cancel_right]
    apply oscillation (fun t => (smooth.differentiable (by simp) t).hasDerivAt)
      (R := |y - x|) _ le_rfl
    intro t _
    rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact (derivatives 1 le_rfl t).trans le

theorem Bounds.slope_lip (b : Bounds q M) (x y : ℝ) :
    |slope q y - slope q x| ≤ M * |y - x| := by
  apply oscillation (slope_deriv b.cont) (R := |y - x|) _ le_rfl
  intro t _
  rw [abs_neg]
  exact b.bounded t

theorem Bounds.taylor (b : Bounds q M) (x y : ℝ) :
    |probe q y - probe q x - slope q x * (y - x) + center q x / 2 * (y - x) ^ 2| ≤
      M * |y - x| ^ 3 := by
  let D (t : ℝ) := slope q t - slope q x + center q x * (t - x)
  let F (t : ℝ) := probe q t - probe q x - slope q x * (t - x) + center q x / 2 * (t - x) ^ 2
  have dD (t : ℝ) : HasDerivAt D (center q x - center q t) t := by
    have h := ((slope_deriv b.cont t).sub_const (slope q x)).add
      (((hasDerivAt_id' t).sub_const x).const_mul (center q x))
    convert h using 1
    ring
  have dF (t : ℝ) : HasDerivAt F (D t) t := by
    have h := (((probe_deriv b.cont t).sub_const (probe q x)).sub
      (((hasDerivAt_id' t).sub_const x).const_mul (slope q x))).add
        ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (center q x / 2))
    convert h using 1
    unfold D
    ring
  have estimate (z : ℝ) (hz : |z - x| ≤ |y - x|) : |D z| ≤ M * |y - x| ^ 2 := by
    have upper (t) (ht : |t - x| ≤ |y - x|) : |center q x - center q t| ≤ M * |y - x| := by
      rw [abs_sub_comm]
      exact (b.lip x t).trans (mul_le_mul_of_nonneg_left ht b.pos)
    have h := oscillation dD upper hz
    rw [show D x = 0 by simp [D], sub_zero] at h
    rw [sq, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg b.pos (abs_nonneg _)))
  have h := oscillation dF estimate le_rfl
  rw [show F x = 0 by simp [F], sub_zero, mul_assoc, ← pow_succ] at h
  exact h

theorem Bounds.inside (b : Bounds q M) (x s : ℝ) (hy : x + s ∈ J) :
    |edge q x s + slope q x * s - center q x / 2 * s ^ 2| ≤ M * |s| ^ 3 := by
  have h := b.taylor x (x + s)
  rw [add_sub_cancel_left] at h
  rw [edge, ite_eq_left hy]
  obtain ⟨a, r⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [r], by linarith only [a]⟩

theorem Bounds.missing (b : Bounds q M) (hx : x ∈ J) (hy : x + s ∉ J) :
    |slope q x| ≤ M * |s| := by
  obtain ⟨l, r⟩ := endpoints b.cont
  rcases le_or_gt (x + s) 0 with left | right
  · have h := b.slope_lip 0 x
    rw [l, sub_zero, sub_zero, abs_of_pos hx.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (show x ≤ |s| by linarith only [left, neg_le_abs s]) b.pos)
  · have bound := le_of_not_gt (show ¬ x + s < 1 from fun h => hy ⟨right, h⟩)
    have h := b.slope_lip 1 x
    rw [r, sub_zero, abs_of_neg (sub_neg.mpr hx.2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (show -(x - 1) ≤ |s| by linarith only [bound, le_abs_self s]) b.pos)

private theorem Bounds.edge_error (b : Bounds q M) (hx : x ∈ J) (hs : |s| ≤ 1) :
    |edge q x s + slope q x * s - center q x / 2 * s ^ 2| ≤ 2 * M * s ^ 2 := by
  by_cases hy : x + s ∈ J
  · apply (b.inside x s hy).trans
    rw [pow_succ, sq_abs, ← mul_assoc]
    have h := mul_nonneg b.pos (sq_nonneg s)
    exact (mul_le_of_le_one_right h hs).trans (by linarith only [h])
  · rw [edge, ite_eq_right hy, zero_add]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), abs_of_nonneg (sq_nonneg s)]
    have a := mul_le_mul_of_nonneg_right (b.missing hx hy) (abs_nonneg s)
    rw [mul_assoc, ← sq, sq_abs] at a
    have c := mul_le_mul_of_nonneg_right (b.bounded x) (sq_nonneg s)
    linarith only [a, c, mul_nonneg b.pos (sq_nonneg s)]

theorem Bounds.pair_bound (b : Bounds q M) (hx : x ∈ J) (hs : |s| ≤ 1) :
    |pair q x s| ≤ 5 * M * s ^ 2 := by
  have a := b.edge_error hx hs
  have r := b.edge_error hx (s := -s) (by rwa [abs_neg])
  obtain ⟨a₁, a₂⟩ := abs_le.mp a
  obtain ⟨r₁, r₂⟩ := abs_le.mp r
  obtain ⟨c₁, c₂⟩ := abs_le.mp (b.bounded x)
  unfold pair
  exact abs_le.mpr ⟨by linarith only [a₁, r₁, mul_le_mul_of_nonneg_right c₁ (sq_nonneg s)],
    by linarith only [a₂, r₂, mul_le_mul_of_nonneg_right c₂ (sq_nonneg s)]⟩

theorem Bounds.interior (b : Bounds q M) (hp : x + s ∈ J) (hm : x + -s ∈ J) :
    |pair q x s - center q x * s ^ 2| ≤ 2 * M * |s| ^ 3 := by
  obtain ⟨a₁, a₂⟩ := abs_le.mp (b.inside x s hp)
  have r := b.inside x (-s) hm
  rw [abs_neg] at r
  obtain ⟨r₁, r₂⟩ := abs_le.mp r
  unfold pair
  exact abs_le.mpr ⟨by linarith only [a₁, r₁], by linarith only [a₂, r₂]⟩

end NonLocalLib.Kernel.Neumann

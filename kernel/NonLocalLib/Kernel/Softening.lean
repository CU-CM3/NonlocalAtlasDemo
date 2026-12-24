module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous piecewise linear softening and bond damage

A clipped affine ramp gives global bounds that remain valid across
all of its breakpoints. Force vanishes before complete compression,
so a collapsed deformed bond cannot contribute to this law.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Kernel.Softening

def clip (a b x : ℝ) : ℝ := max a (min x b)
def ramp (a b x : ℝ) : ℝ := (clip a b x - a) / (b - a)

variable {a b x : ℝ}

theorem clip_bounds (hab : a < b) (x : ℝ) : a ≤ clip a b x ∧ clip a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩

theorem clip_change (a b x y : ℝ) : |clip a b x - clip a b y| ≤ |x - y| := by
  have h₀ : LipschitzWith 1 (id : ℝ → ℝ) := by intro x y; simp
  have h : LipschitzWith 1 (clip a b) := (h₀.min_const b).const_max a
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

theorem ramp_bounds (hab : a < b) (x : ℝ) : 0 ≤ ramp a b x ∧ ramp a b x ≤ 1 := by
  obtain ⟨hl, hr⟩ := clip_bounds hab x
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hr _)⟩

theorem ramp_change (hab : a < b) (x y : ℝ) :
    |ramp a b x - ramp a b y| ≤ (b - a)⁻¹ * |x - y| := by
  rw [ramp, ramp, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (sub_pos.mpr hab), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (clip_change a b x y) (sub_nonneg.mpr hab.le)

theorem ramp_zero (hx : x ≤ a) (b : ℝ) : ramp a b x = 0 := by
  simp [ramp, clip, max_eq_left ((min_le_left x b).trans hx)]

theorem ramp_one (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  rw [ramp, clip, min_eq_right hx, max_eq_right hab.le, div_self (sub_pos.mpr hab).ne']

theorem ramp_mid (hx : a ≤ x) (hy : x ≤ b) : ramp a b x = (x - a) / (b - a) := by
  rw [ramp, clip, min_eq_left hy, max_eq_right hx]

theorem one_sub_ramp_mid (hab : a < b) (hx : a ≤ x) (hy : x ≤ b) :
    1 - ramp a b x = (b - x) / (b - a) := by
  rw [ramp_mid hx hy]
  have h := (sub_pos.mpr hab).ne'
  field_simp
  ring

/-- Full compression cut-off a, elastic interval [b,c], tensile cut-off d. -/
structure Thresholds where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  floor : -1 < a
  compression : a < b
  negative : b < 0
  tension : 0 ≤ c
  failure : c < d

namespace Thresholds

variable (s : Thresholds)

theorem middle : s.b < s.c := s.negative.trans_le s.tension

def force (x : ℝ) : ℝ :=
  s.b * ramp s.a s.b x + (clip s.b s.c x - s.b) - s.c * ramp s.c s.d x

def damage (x : ℝ) : ℝ := 1 - ramp s.c s.d x

def bound : ℝ := |s.b| + (s.c - s.b) + |s.c|
def slope : ℝ := |s.b| * (s.b - s.a)⁻¹ + 1 + |s.c| * (s.d - s.c)⁻¹
def loss : ℝ := (s.d - s.c)⁻¹

theorem bound_pos : 0 < s.bound := by
  have h := sub_pos.mpr s.middle
  unfold bound
  positivity

theorem slope_pos : 0 < s.slope := by
  have h := sub_pos.mpr s.compression
  have h' := sub_pos.mpr s.failure
  unfold slope
  positivity

theorem loss_pos : 0 < s.loss := inv_pos.mpr (sub_pos.mpr s.failure)

theorem force_below {x : ℝ} (hx : x ≤ s.a) : s.force x = 0 := by
  have hy := hx.trans s.compression.le
  rw [force, ramp_zero hx, ramp_zero (hy.trans s.middle.le), clip,
    min_eq_left (hy.trans s.middle.le), max_eq_left hy]
  ring

theorem force_zero : s.force 0 = 0 := by
  rw [force, ramp_one s.compression s.negative.le, ramp_zero s.tension, clip,
    min_eq_left s.tension, max_eq_right s.negative.le]
  ring

/-- Explicit piecewise form, including a continuous value at each endpoint. -/
theorem force_eq (x : ℝ) : s.force x =
    if x ≤ s.a then 0 else
    if x < s.b then s.b * ((x - s.a) / (s.b - s.a)) else
    if x ≤ s.c then x else
    if x < s.d then s.c * ((s.d - x) / (s.d - s.c)) else 0 := by
  split
  · exact s.force_below (by assumption)
  next ha =>
    split
    next hb =>
      have hc := hb.le.trans s.middle.le
      rw [force, ramp_mid (le_of_not_ge ha) hb.le, ramp_zero hc, clip,
        min_eq_left hc, max_eq_left hb.le]
      ring
    next hb =>
      have hb' := le_of_not_gt hb
      rw [force, ramp_one s.compression hb']
      split
      next hc =>
        rw [ramp_zero hc, clip, min_eq_left hc, max_eq_right hb']
        ring
      next hc =>
        have hc' := le_of_not_ge hc
        rw [clip, min_eq_right hc', max_eq_right s.middle.le]
        split
        next hd =>
          rw [← one_sub_ramp_mid s.failure hc' hd.le]
          ring
        next hd =>
          rw [ramp_one s.failure (le_of_not_gt hd)]
          ring

theorem damage_eq (x : ℝ) : s.damage x =
    if x < s.c then 1 else
    if x ≤ s.d then (s.d - x) / (s.d - s.c) else 0 := by
  unfold damage
  split
  next hc => rw [ramp_zero hc.le, sub_zero]
  next hc =>
    split
    next hd => exact one_sub_ramp_mid s.failure (le_of_not_gt hc) hd
    next hd => rw [ramp_one s.failure (le_of_not_ge hd), sub_self]

theorem damage_bounds (x : ℝ) : 0 ≤ s.damage x ∧ s.damage x ≤ 1 := by
  obtain ⟨hl, hr⟩ := ramp_bounds s.failure x
  exact ⟨sub_nonneg.mpr hr, sub_le_self _ hl⟩

theorem damage_change (x y : ℝ) : |s.damage x - s.damage y| ≤ s.loss * |x - y| := by
  rw [damage, damage, sub_sub_sub_cancel_left, abs_sub_comm]
  exact ramp_change s.failure x y

theorem force_bound (x : ℝ) : |s.force x| ≤ s.bound := by
  obtain ⟨hl, hr⟩ := clip_bounds s.middle x
  have h (a b c : ℝ) (hab : a < b) : |c * ramp a b x| ≤ |c| := by
    obtain ⟨h0,h1⟩ := ramp_bounds hab x
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h _ _ _ s.compression) ?_)) (h _ _ _ s.failure))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_sub_right hr _

theorem force_change (x y : ℝ) : |s.force x - s.force y| ≤ s.slope * |x - y| := by
  have h (a b c : ℝ) (hab : a < b) :
      |c * (ramp a b x - ramp a b y)| ≤ |c| * (b - a)⁻¹ * |x - y| := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ramp_change hab x y) (abs_nonneg _)
  rw [show s.force x - s.force y =
      s.b * (ramp s.a s.b x - ramp s.a s.b y) + (clip s.b s.c x - clip s.b s.c y) -
      s.c * (ramp s.c s.d x - ramp s.c s.d y) by unfold force; ring,
      slope, add_mul, add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h _ _ _ s.compression) (clip_change _ _ _ _))) (h _ _ _ s.failure))

end Thresholds

end NonLocalLib.Kernel.Softening

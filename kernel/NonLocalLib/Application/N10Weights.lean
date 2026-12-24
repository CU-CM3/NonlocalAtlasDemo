module

public import NonLocalLib.Application.N10Cylinder
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two admissible vertical multipliers for the energy-space proof.
The second multiplier gives the error of the cutoff, rather than the
cutoff itself. At its two breakpoints any value of the derivative works
for a nonatomic vertical measure. -/

@[expose] public section

noncomputable section
open Real Filter

namespace NonLocalLib.Application.N10.Cylinder

def weightSlope (k Z z : ℝ) := if z < Z/2 then k * w k Z z else 0
def tail (Z z : ℝ) := min 1 (max 0 (2/Z * (z-Z/2)))
def slope (Z z : ℝ) := if Z/2 < z ∧ z < Z then 2/Z else 0

structure Admissible (Z : ℝ) (p d : ℝ → ℝ) : Prop where
  cont : Continuous p
  deriv : ∀ z, z ≠ Z/2 → z ≠ Z → HasDerivAt p (d z) z
  bound : ∃ C : ℝ, ∀ z, |p z| ≤ C ∧ |d z| ≤ C

variable {Z k : ℝ}

lemma exponential (hk : 0 < k) : Admissible Z (w k Z) (weightSlope k Z) where
  cont := by unfold w; fun_prop
  deriv z hz _ := by
    rcases lt_or_gt_of_ne hz with h|h
    · have q := ((hasDerivAt_id' z).const_mul k).exp
      rw [mul_one,mul_comm] at q
      simp only [weightSlope,ite_eq_left h,w,min_eq_left h.le]
      apply q.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with y hy
      rw [w,min_eq_left (le_of_lt hy)]
    · rw [weightSlope,ite_eq_right h.not_gt]
      apply (hasDerivAt_const z (exp (k*(Z/2)))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with y hy
      rw [w,min_eq_right (le_of_lt hy)]
  bound := by
    refine ⟨exp (k*(Z/2)) + k * exp (k*(Z/2)),fun z => ?_⟩
    have h : w k Z z ≤ exp (k*(Z/2)) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le)
    have hp : 0 < w k Z z := exp_pos _
    refine ⟨by rw [abs_of_pos hp]; exact h.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    rw [weightSlope]
    split
    · rw [abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left h hk.le).trans (le_add_of_nonneg_left (by positivity))
    · rw [abs_zero]; positivity

lemma tail_low (hz : 1 ≤ Z) {z : ℝ} (h : z ≤ Z/2) : tail Z z = 0 := by
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 / Z from by
    have : 0 < Z := by linarith
    positivity) (sub_nonpos.mpr h)
  rw [tail,max_eq_left q,min_eq_right (by norm_num)]

lemma tail_high (hz : 1 ≤ Z) {z : ℝ} (h : Z ≤ z) : tail Z z = 1 := by
  have hp : 0 < Z := by linarith
  have q : 1 ≤ 2 / Z * (z-Z/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]; linarith
  rw [tail,min_eq_left (q.trans (le_max_right _ _))]

lemma tail_linear (hz : 1 ≤ Z) {z : ℝ} (h : Z/2 ≤ z) (g : z ≤ Z) :
    tail Z z = 2 / Z * (z-Z/2) := by
  have hp : 0 < Z := by linarith
  have p : 0 ≤ 2 / Z * (z-Z/2) := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have q : 2 / Z * (z-Z/2) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]; linarith
  rw [tail,max_eq_right p,min_eq_right q]

lemma tail_bounds (hz : 1 ≤ Z) (z : ℝ) : |tail Z z| ≤ 1 ∧ |slope Z z| ≤ 2 := by
  have hp : 0 < Z := by linarith
  constructor
  · rw [abs_of_nonneg (show 0 ≤ tail Z z from le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  · rw [slope]
    split
    · rw [abs_of_pos (by positivity),div_le_iff₀ hp]; linarith
    · norm_num

lemma piecewise (hz : 1 ≤ Z) : Admissible Z (tail Z) (slope Z) where
  cont := by unfold tail; fun_prop
  deriv z hp hq := by
    rcases lt_or_gt_of_ne hp with h|h
    · rw [slope, ite_eq_right (by exact fun a => h.not_gt a.1)]
      apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with y hy
      exact tail_low hz (le_of_lt hy)
    rcases lt_or_gt_of_ne hq with j|j
    · rw [slope, ite_eq_left ⟨h,j⟩]
      have q := ((hasDerivAt_id' z).sub_const (Z/2)).const_mul (2/Z)
      rw [mul_one] at q
      apply q.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h, gt_mem_nhds j] with y hy gy
      exact tail_linear hz (le_of_lt hy) (le_of_lt gy)
    · rw [slope, ite_eq_right (by exact fun a => j.not_gt a.2)]
      apply (hasDerivAt_const z (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds j] with y hy
      exact tail_high hz (le_of_lt hy)
  bound := ⟨2,fun z => ⟨(tail_bounds hz z).1.trans (by norm_num),(tail_bounds hz z).2⟩⟩

end NonLocalLib.Application.N10.Cylinder

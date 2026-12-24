module

public import NonLocalLib.Application.S12InterpolationHat
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Exact autocorrelation of the scalar cubic spline

The scale in (24) is twice the grid spacing. On the
dimensionless line the basis is precisely the integral
of two translated unit hats.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

theorem overlap_inner {d : ℝ} (a : 0 ≤ d) (b : d ≤ 1) :
    (∫ t, overlap d t) = phi (d/2) := by
  have l := quadratic_integral (a := d-1) (b := 0) d 1 (2-d) (1-d)
    (by linarith) (by
      intro t h k
      unfold overlap
      rw [hat_left (by linarith) k,hat_left (by linarith) (by linarith)]
      ring)
  have m := quadratic_integral (a := 0) (b := d) d (-1) d (1-d) a (by
    intro t h k
    unfold overlap
    rw [hat_right h (by linarith),hat_left (by linarith) (by linarith)]
    ring)
  have r := quadratic_integral (a := d) (b := 1) d 1 (-(2+d)) (1+d) b (by
    intro t h k
    unfold overlap
    rw [hat_right (by linarith) k,hat_right (by linarith) (by linarith)]
    ring)
  rw [overlap_window (by linarith),← intervalIntegral.integral_add_adjacent_intervals
    (overlap_interval d (d-1) 0) (overlap_interval d 0 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (overlap_interval d 0 d) (overlap_interval d d 1),l,m,r,inner ⟨a,b⟩]
  unfold antiderivative
  ring

theorem overlap_outer {d : ℝ} (a : 1 ≤ d) (b : d ≤ 2) :
    (∫ t, overlap d t) = phi (d/2) := by
  have r := quadratic_integral (a := d-1) (b := 1) d (-1) d (1-d) (by linarith) (by
    intro t h k
    unfold overlap
    rw [hat_right (by linarith) k,hat_left (by linarith) (by linarith)]
    ring)
  rw [overlap_window b,r,outer ⟨a,b⟩]
  unfold antiderivative
  ring

theorem overlap_far {d : ℝ} (a : 2 < d) :
    (∫ t, overlap d t) = phi (d/2) := by
  have z : overlap d = fun _ => 0 := by
    funext t
    unfold overlap
    by_cases e : 1 ≤ t
    · rw [hat_zero (e.trans (le_abs_self _)),zero_mul]
    have k : 1 ≤ |t-d| := le_trans (by linarith) (neg_le_abs _)
    rw [hat_zero k,mul_zero]
  rw [z,integral_zero]
  unfold phi
  split_ifs <;> linarith

theorem overlap_formula {d : ℝ} (a : 0 ≤ d) :
    (∫ t, overlap d t) = phi (d/2) := by
  rcases le_or_gt d 1 with b|b
  · exact overlap_inner a b
  rcases le_or_gt d 2 with e|e
  · exact overlap_outer b.le e
  exact overlap_far e

theorem hats_integrable (a b : ℝ) :
    Integrable (fun t => hat (t-a) * hat (t-b)) := by
  have h := hat_cont
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a-1) (b := a+1))
  intro t ht
  by_contra p
  have q : 1 ≤ |t-a| := by
    by_contra! z
    rw [abs_lt] at z
    exact p ⟨by linarith,by linarith⟩
  exact ht (by simp only [hat_zero q,zero_mul])

theorem translated_overlap {a b : ℝ} (h : a ≤ b) :
    (∫ t, hat (t-a)*hat (t-b)) = phi (|a-b|/2) := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),← overlap_formula (sub_nonneg.mpr h),
    ← integral_add_right_eq_self (overlap (b-a)) (-a)]
  apply integral_congr_ae
  filter_upwards with t
  rw [overlap,show t+ -a = t-a by ring,show t-a-(b-a) = t-b by ring]

theorem autocorrelation (a b : ℝ) :
    (∫ t, hat (t-a)*hat (t-b)) = phi (|a-b|/2) := by
  rcases le_total a b with e|e
  · exact translated_overlap e
  rw [abs_sub_comm a b,← translated_overlap e]
  exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))

#print axioms autocorrelation

end NonLocalLib.Application.S12.Interpolation

module

public import NonLocalLib.Application.N16JacobiDiameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-part differentiation including at the free endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem posPow_deriv_pos (p : ℝ) (hx : 0 < x) :
    HasDerivAt (posPow p) (p*posPow (p-1) x) x := by
  rw [posPow_of_pos _ hx]
  apply (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with z hz using posPow_of_pos p hz

theorem posPow_deriv (hp : 1 < p) (x : ℝ) :
    HasDerivAt (posPow p) (p*posPow (p-1) x) x := by
  have hp' := one_pos.trans hp
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [posPow_zero (sub_pos.mpr hp) hx.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with z hz using posPow_zero hp' hz.le
  · rw [posPow_zero (sub_pos.mpr hp) le_rfl,mul_zero]
    have h := Real.hasDerivAt_rpow_const (x:=0) (Or.inr hp.le)
    rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at h
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=(0:ℝ))]
    apply HasDerivWithinAt.union
    · exact (hasDerivWithinAt_const _ _ (0:ℝ)).congr
        (fun _ hz => posPow_zero hp' hz) (posPow_zero hp' le_rfl)
    · exact h.hasDerivWithinAt.congr (fun z hz => by rw [posPow,max_eq_left hz])
        (by rw [posPow,max_self])
  exact posPow_deriv_pos p hx

theorem power_diff (hs : 0 < s) (hl : s < 1) (x y : ℝ) :
    |posPow s x - posPow s y| ≤ |x-y|^s := by
  have h (a b : ℝ) : posPow s a - posPow s b ≤ |a-b|^s := by
    have ha : max a 0 ≤ |a-b| + max b 0 := by
      apply max_le
      · linarith only [le_abs_self (a-b),le_max_left b 0]
      · positivity
    have hb := Real.rpow_le_rpow (le_max_right _ _) ha hs.le
    have hc := Real.rpow_add_le_add_rpow (abs_nonneg (a-b)) (le_max_right b 0) hs.le hl.le
    exact sub_le_iff_le_add.mpr (hb.trans hc)
  exact abs_sub_le_iff.mpr ⟨h x y,by rw [abs_sub_comm x y];exact h y x⟩

end NonLocalLib.Application.N16.Jacobi

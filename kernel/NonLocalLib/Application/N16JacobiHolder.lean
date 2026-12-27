module

public import NonLocalLib.Application.N16JacobiDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A first derivative estimate on a compact interval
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
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}

structure Control (s p a b C L : ℝ) : Prop where
  nonneg : 0 ≤ C
  pos : 0 ≤ L
  derivative : ∀ x ∈ Icc a b, HasDerivAt (posPow p) (p*posPow (p-1) x) x
  size : ∀ x ∈ Icc a b, |posPow (p-1) x| ≤ L
  variation : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ 1 →
    |posPow (p-1) x - posPow (p-1) y| ≤ C*|x-y|^s

theorem sublinear_lower (hs : 0 < s) (hl : s < 1) (hx : 0 ≤ x) (ha : x ≤ 1) : x ≤ x^s := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow hs.ne']
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h ha hl.le

theorem lip_control (hs : 0 < s) (hl : s < 1)
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (D x) x) (hc : ContinuousOn D (Icc a b)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ 1 → |F x - F y| ≤ C*|x-y|^s := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro x hx y hy h
  have hb (z : ℝ) (hz : z ∈ Icc a b) : ‖deriv F z‖ ≤ |C| := by
    rw [(hd z hz).deriv]
    exact (hC z hz).trans (le_abs_self C)
  have hu := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => (hd _ hz).differentiableAt) hb hy hx
  simp only [Real.norm_eq_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sublinear_lower hs hl (abs_nonneg _) h) (abs_nonneg _))

theorem power_cont (p : ℝ) (ha : 0 < a) (b : ℝ) : ContinuousOn (posPow p) (Icc a b) :=
  fun _ hx => (posPow_deriv_pos p (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem make_control (hd : ∀ x ∈ Icc a b, HasDerivAt (posPow p) (p*posPow (p-1) x) x)
    (hc : ContinuousOn (posPow (p-1)) (Icc a b))
    (hC : 0 ≤ C) (hv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ 1 →
      |posPow (p-1) x - posPow (p-1) y| ≤ C*|x-y|^s) :
    ∃ L, Control s p a b C L := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨|L|,hC,abs_nonneg _,hd,fun x hx => (hL x hx).trans (le_abs_self L),hv⟩

end NonLocalLib.Application.N16.Jacobi

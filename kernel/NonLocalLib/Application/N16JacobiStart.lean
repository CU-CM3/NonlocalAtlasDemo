module

public import NonLocalLib.Application.N16JacobiInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial conditions for reciprocal primitives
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

theorem same_deriv {F G : ℝ → ℝ} (h : a ≤ b)
    (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt F d x ∧ HasDerivAt G d x)
    (ha : F a = G a) : F b = G b := by
  have hi : ∀ x ∈ Ioo a b, HasDerivAt (F-G) ((fun _ => (0:ℝ)) x) x := by
    intro x hx
    obtain ⟨d,h₁,h₂⟩ := hd x hx
    simpa only [sub_self] using h₁.sub h₂
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (hf.sub hg) hi
    intervalIntegrable_const
  simpa [Pi.sub_apply,ha,sub_eq_zero,eq_comm] using he

theorem far (ht : 0 < t) (hy : 0 < y) (hq : quad t b y ≤ 0) (hr : y⁻¹ < r) :
    height t b r ≤ 0 := by
  have hr' := (inv_pos.mpr hy).trans hr
  have h : 1 ≤ r*y := (div_le_iff₀ hy).mp (by rw [one_div]; exact hr.le)
  have hi : (t*y + 2*b)*y ≤ 1 := by unfold quad at hq;linarith
  have ha := (mul_le_mul_iff_left₀ hy).mp (hi.trans h)
  unfold height
  linarith only [mul_le_mul_of_nonneg_right ha hr'.le,mul_le_mul_of_nonneg_left h ht.le]

theorem part_zero (hs : 0 < s) (ht : 0 < t) (hy : 0 < y) (hq : quad t b y ≤ 0) :
    part s t b y = 0 := by
  have he : response s s t b y⁻¹ = ∫ r in Ioi y⁻¹, t^s*r^(-(1+2*s)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [ray,posPow_of_pos s ht,posPow_zero hs (far ht hy hq hr),sub_zero]
  rw [part,he,integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hy),
    show -(1+2*s)+1 = -(2*s) by ring,Real.inv_rpow hy.le,Real.rpow_neg hy.le,inv_inv]
  field_simp
  ring

end NonLocalLib.Application.N16.Jacobi

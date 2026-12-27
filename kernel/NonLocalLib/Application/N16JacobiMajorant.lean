module

public import NonLocalLib.Application.N16JacobiRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable bounds at zero and at infinity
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
variable {U V D₀ ρ : ℝ}

def both (s p t b r : ℝ) := ray s p t b r + ray s p t (-b) r

theorem both_cont (hp : 0 < p) (s t b : ℝ) : ContinuousOn (both s p t b) (Ioi 0) :=
  (ray_cont hp s t b).add (ray_cont hp s t (-b))

theorem both_short (hc : Control s p U V C L) (hs : 0 < s) (hl : s < 1)
    (hp : 0 < p) (ht : t ∈ Icc (U+δ) (V-δ)) (hd : δ ≤ 1)
    (hB : |b| ≤ B) (hr : 0 < r) (he : r ≤ 1) (he' : (2*B+1)*r ≤ δ) :
    ‖both s p t b r‖ ≤ 2*coeff s p C L (2*B+1)*r^(-s) := by
  have ha := hc.short hs hl hp ht hd hB hr he he'
  have hb := hc.short hs hl hp ht hd (show |-b| ≤ B by rwa [abs_neg]) hr he he'
  have hh : |(posPow p t-posPow p (height t b r))+
      (posPow p t-posPow p (height t (-b) r))| ≤ 2*coeff s p C L (2*B+1)*r^s*r := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  rw [both,ray,ray,← add_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_assoc,← mul_assoc (r^s) r,← Real.rpow_add_one hr.ne',← Real.rpow_add hr]
  ring_nf

theorem both_far (hp : 0 < p) (ht : t ≤ V) (hB : |b| ≤ B) (hr : 0 < r) :
    ‖both s p t b r‖ ≤ (2*(max V 0 + B^2)^p)*r^(-(1+2*s)) := by
  have hb := (abs_nonneg _).trans hB
  have hh := add_le_add (max_le_max ht (le_refl (0:ℝ))) (sq_le_sq.mpr
    (show |b| ≤ |B| by rwa [abs_of_nonneg hb]))
  have hp' := Real.rpow_le_rpow (show 0 ≤ max t 0+b^2 by positivity) hh hp.le
  have ha := (norm_add_le _ _).trans (add_le_add (ray_bound hp s t b hr) (ray_bound hp s t (-b) hr))
  rw [neg_sq,← two_mul,← mul_assoc] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (by norm_num)) (by positivity))

end NonLocalLib.Application.N16.Jacobi

module

public import NonLocalLib.Application.H7SideExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented convex cones for positive mixtures of relaxation modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}

structure Cone (d j : ℝ) (x : ℂ) : Prop where
  side : 0 ≤ j*x.im
  lower : 0 ≤ x.re + d*(j*x.im)

namespace Cone

theorem nonneg (h : Cone d j x) (hj : |j| = 1) : j*x.im = |x.im| := by
  rw [← abs_of_nonneg h.side,abs_mul,hj,one_mul]

theorem inv (h : Cone d j x) : Cone d (-j) x⁻¹ := by
  constructor
  · rw [Complex.inv_im,← mul_div_assoc,neg_mul_neg]
    exact div_nonneg h.side (Complex.normSq_nonneg x)
  · rw [Complex.inv_re,Complex.inv_im,← mul_div_assoc,neg_mul_neg,← mul_div_assoc,
      ← add_div]
    exact div_nonneg h.lower (Complex.normSq_nonneg x)

theorem move (h : Cone d j x) (ht : 0 ≤ t) : Cone d j (x+(t:ℂ)) where
  side := by simpa using h.side
  lower := by simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    add_zero];linarith [h.lower]

theorem bound (h : Cone d j x) (hd : 0 ≤ d) (hj : |j| = 1) :
    ‖x‖ ≤ x.re+(2*d+1)*(j*x.im) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [← h.nonneg hj]
  rcases le_total 0 x.re with a|a
  · rw [abs_of_nonneg a];linarith [mul_nonneg hd h.side]
  · rw [abs_of_nonpos a];linarith [h.lower]

theorem wedge (h : Cone d j x) (hj : |j| = 1)
    (hk : 1 ≤ K) (hd : (2*K+1)*d ≤ 1) : Wedge K x := by
  unfold Wedge
  rw [← h.nonneg hj]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [← h.nonneg hj]
  have m := mul_le_mul_of_nonneg_right hd h.side
  rcases le_total 0 x.re with a|a
  · rw [abs_of_nonneg a]
    nlinarith [h.side]
  · rw [abs_of_nonpos a]
    linarith [mul_nonneg (show 0 ≤ 2*K+1 by linarith) h.lower]

end Cone

end NonLocalLib.Application.H7.OneSided

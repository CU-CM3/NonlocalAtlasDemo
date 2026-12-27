module

public import NonLocalLib.Application.H7SideSector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power symbols on the untruncated rays and the inner arc
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}
variable {θ φ R : ℝ}
open NonLocalLib.Application.H9Continue

theorem arg_on_ray (hr : 0 < r) (h : |φ| < π) : (point r φ).arg = φ := by
  rw [point,Complex.arg_ofReal_mul hr,direction,Complex.arg_exp_mul_I,toIocMod_eq_self]
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

theorem Narrow.cone (g : Narrow K d θ) (hx : |x.arg| ≤ θ) :
    ∃ j : ℝ, |j| = 1 ∧ Cone (d/2) j x := by
  have q := mul_le_mul_of_nonneg_left (g.direction_bound hx) (norm_nonneg x)
  have a : 0 ≤ x.re + d/2*|x.im| := by
    rw [← Complex.norm_mul_cos_arg x,← Complex.norm_mul_sin_arg x,
      abs_mul,abs_of_nonneg (norm_nonneg x)]
    linarith
  rcases le_total 0 x.im with h|h
  · rw [abs_of_nonneg h] at a
    exact ⟨1,abs_one,by simpa using h,by simpa using a⟩
  · rw [abs_of_nonpos h] at a
    exact ⟨-1,by simp,by simpa using h,by simpa using a⟩

theorem Narrow.power (g : Narrow K d θ) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hr : 0 < r) (h : |φ| ≤ θ) : Wedge K (point r φ ^ (α:ℂ)) := by
  have hp : |φ| *α ≤ θ := (mul_le_of_le_one_right (abs_nonneg _) ha').trans h
  have hx : point r φ ≠ 0 := norm_ne_zero_iff.mp (by rw [point_norm hr.le];exact hr.ne')
  have hu : |(point r φ ^ (α:ℂ)).arg| ≤ θ := by
    rw [Complex.cpow_def_of_ne_zero hx,Complex.arg_exp]
    have e : (Complex.log (point r φ)*(α:ℂ)).im = φ*α := by
      simp [Complex.mul_im,Complex.log_im,arg_on_ray hr (h.trans_lt g.limit)]
    rw [e,(toIocMod_eq_self _).mpr]
    · rw [abs_mul,abs_of_nonneg ha]
      exact hp
    · have l : |φ*α| < π := by rw [abs_mul,abs_of_nonneg ha];exact hp.trans_lt g.limit
      constructor <;> linarith [(abs_lt.mp l).1,(abs_lt.mp l).2]
  obtain ⟨j,hj,u⟩ := g.cone hu
  exact (u.shrink g.slope.le).wedge hj g.size g.tilt

end NonLocalLib.Application.H7.OneSided

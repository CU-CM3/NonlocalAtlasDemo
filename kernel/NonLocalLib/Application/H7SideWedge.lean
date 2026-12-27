module

public import NonLocalLib.Application.H7SideComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolvent stability without self-adjointness
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}

/-- This sector contains a neighborhood of the closed right half-plane for K ≥ 1. -/
def Wedge (K : ℝ) (z : ℂ) := ‖z‖ ≤ 2*(K*z.re + |z.im|)

def gain (K : ℝ) := 2*(K+1)+1

theorem gain_one (hK : 0 ≤ K) : 1 ≤ gain K := by unfold gain; linarith

theorem Wedge.project {a b : ℂ} {x : ℝ} (hz : Wedge K z) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (ha : |a.im| ≤ K*a.re) (he : b = a + z*(x:ℂ)) :
    ‖z‖*x ≤ 2*(K+1)*‖b‖ := by
  have hr : b.re = a.re + z.re*x := by simp [he,Complex.mul_re]
  have hi : b.im = a.im + z.im*x := by simp [he,Complex.mul_im]
  have d := abs_sub b.im a.im
  rw [show b.im-a.im = z.im*x by rw [hi];ring,abs_mul,abs_of_nonneg hx] at d
  have l := mul_le_mul_of_nonneg_left
    ((le_abs_self b.re).trans (Complex.abs_re_le_norm b)) hK
  rw [hr] at l
  unfold Wedge at hz
  linarith [mul_le_mul_of_nonneg_right hz hx,Complex.abs_im_le_norm b]

theorem Sectorial.flux (h : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K) (g : E) :
    ‖z‖*‖T g‖ ≤ 2*(K+1)*‖g+z • T g‖ := by
  rcases (norm_nonneg (T g)).eq_or_lt with d|d
  · rw [← d,mul_zero];positivity
  have e : inner ℂ (T g) (g+z • T g) = inner ℂ (T g) g + z*((‖T g‖^2:ℝ):ℂ) := by
    rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl
  apply (mul_le_mul_iff_left₀ d).mp
  rw [mul_assoc,← sq]
  exact (hz.project hK (sq_nonneg _) (h g) e).trans
    ((mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans_eq (by ring))

theorem Sectorial.stable (h : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K) (g : E) :
    ‖g‖ ≤ gain K*‖g+z • T g‖ := by
  have h₁ := norm_sub_le (g+z • T g) (z • T g)
  rw [add_sub_cancel_right,norm_smul] at h₁
  unfold gain
  linarith [h.flux hz hK g]

end NonLocalLib.Application.H7.OneSided

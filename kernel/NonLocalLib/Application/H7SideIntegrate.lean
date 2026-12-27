module

public import NonLocalLib.Application.H7SideInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration gives the two different time singularities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {θ φ R d α : ℝ} {μ : Measure ℝ} {smooth : Bool} {ζ : ℂ}
    {L N J : ℂ → E}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
variable {err : E} {A : Narrow K d θ}

def contourCost (θ : ℝ) := 2 * NonLocalLib.Kernel.SectorIntegral.factor (-cos θ) θ 1

theorem Narrow.contour (a : Narrow K d θ) : 0 ≤ contourCost θ :=
  mul_nonneg (by norm_num) (factor_nonneg
    (neg_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt a.angle
      (a.limit.trans (lt_add_of_pos_right _ pi_div_two_pos)))) (pi_div_two_pos.trans a.angle).le 1)

theorem Inversion.integrate (a : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hD : 1 ≤ D) (clk : ClockBound D)
    (S : Sectorial T K) (Q : Sectorial U K) (hc : 0 ≤ C)
    (e : ∀ x, ‖T x-U x‖ ≤ C*‖x‖)
    (b : Inversion T U f g L N J μ smooth K τ t R θ α err) :
    ‖err‖ ≤ contourCost θ * ((1+gain K^2)*C*t^(sigma smooth α-α) +
      timeCost K (budget D)*τ*t^(sigma smooth α-1))*‖f‖ := by
  have geo := geometry_of_sector s
  have sp := ((space_comparison a s ha ha' S Q b.continuous b.semidiscrete hc e
    b.space).controlled s).bound geo
  have tm := ((time_comparison a s ha ha' hD clk b.stieltjes Q b.loads b.finite
    b.full).controlled s).bound geo
  have hp : 0 ≤ sigma smooth α := by cases smooth <;> simp [sigma,ha]
  have q : α-sigma smooth α ≤ 1 := by linarith
  have p : 1-sigma smooth α ≤ 1 := by linarith
  rw [b.identity]
  refine (inversion_norm _ _).trans ((add_le_add sp tm).trans ?_)
  rw [neg_sub,neg_sub,pow_zero,pow_one]
  have h := mul_le_mul_of_nonneg_left (projected b.project)
    (show 0 ≤ contourCost θ*timeCost K (budget D)*τ*t^(sigma smooth α-1) by
      have := a.contour
      have := a.cost hD
      have := s.step
      have := geo.time
      positivity)
  unfold contourCost NonLocalLib.Kernel.SectorIntegral.factor at h ⊢
  rw [max_eq_right q,max_eq_right p,max_self]
  rw [max_self] at h
  linarith

end NonLocalLib.Application.H7.OneSided

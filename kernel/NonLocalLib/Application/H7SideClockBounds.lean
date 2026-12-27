module

public import NonLocalLib.Application.H7SideIntegrands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The retained and omitted parts of the transformed L1 error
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

theorem budget_nonneg (h : 1 ≤ D) : 0 ≤ budget D := by unfold budget;linarith

theorem Narrow.cost (A : Narrow K d θ) (h : 1 ≤ D) : 0 ≤ timeCost K (budget D) := by
  have k := zero_le_one.trans A.size
  exact (zero_le_one.trans (gain_one k)).trans (timeCost_gain k (budget_nonneg h))

theorem near_time (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (hD : 1 ≤ D) (clk : ClockBound D) (p : spectral μ τ t R θ α)
    (Q : Sectorial U K) (j : Solves U K g J) (smooth : Bool) (h : Path t R θ r φ) :
    ‖discreteTime smooth τ μ U J (point r φ) - exactTime smooth α U J (point r φ)‖ ≤
      timeCost K (budget D)*‖g‖*τ^1*r^(1-sigma smooth α-1) := by
  obtain ⟨_,u⟩ := A.strip s h
  obtain ⟨a,b,c⟩ := (p _ _ h).defect u A.slope.le A.small hD clk s.step A.size A.tilt
  have m := (j _ a).clock Q a b (zero_le_one.trans A.size) s.step.le
    (budget_nonneg hD) (j _ b) smooth (norm_shift _ _) c
  have hr := s.radius.trans_le h.radius
  rw [point_norm hr.le] at m
  rw [norm_sub_rev,pow_one,show 1-sigma smooth α-1 = -(sigma smooth α) by ring,
    Real.rpow_neg hr.le,← div_eq_mul_inv,mul_comm _ τ]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr ((mul_comm _ _).trans_le m)

theorem far_time (A : Narrow K d θ) (ha : 0 ≤ α) (ha' : α ≤ 1) (hD : 1 ≤ D)
    (Q : Sectorial U K) (j : Solves U K g J) (smooth : Bool) (hr : 0 < r) (hp : |φ| ≤ θ) :
    ‖exactTime smooth α U J (point r φ)‖ ≤
      timeCost K (budget D)*‖g‖*r^(1-sigma smooth α-1-((1:ℕ):ℝ)) := by
  have h := A.power ha ha' hr hp
  have k := zero_le_one.trans A.size
  have m := (j _ h).tail Q h k smooth (norm_shift (point r φ) α)
  rw [point_norm hr.le] at m
  rw [exactTime,norm_smul,norm_inv,point_norm hr.le,
    show 1-sigma smooth α-1-((1:ℕ):ℝ) = 0-sigma smooth α-1 by push_cast;ring]
  apply scaled hr
  rw [Real.rpow_zero,one_mul]
  exact m.trans (mul_le_mul_of_nonneg_right (timeCost_gain k (budget_nonneg hD))
    (norm_nonneg _))

end NonLocalLib.Application.H7.OneSided

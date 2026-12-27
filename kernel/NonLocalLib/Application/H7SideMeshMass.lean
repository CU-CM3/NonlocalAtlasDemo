module

public import NonLocalLib.Application.H7SideSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An L² estimate from the local integrated translation differences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

theorem mass_bound {u : Pivot} (hh : h ∈ Ioc (0:ℝ) 1) (hs : Small u h r) :
    (∫ x, ∫ t, spread u t x ∂steps h ∂Slide.segment) ≤ h*(2*r^2) := by
  have hi := spread_prod hh hs
  rw [← integral_integral_swap hi]
  have he : h*(2*r^2) = ∫ _t, 2*r^2 ∂steps h := by
    rw [integral_const,smul_eq_mul]
    simp [steps,Real.volume_real_Ioc,hh.1.le]
  rw [he]
  apply integral_mono_ae hi.integral_prod_left (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.uncurry]
  rw [spread_cost u ⟨ht.1.le,ht.2.trans hh.2⟩]
  exact mul_le_mul_of_nonneg_left (hs t ht) (by norm_num)

theorem mesh_mass {u w : Pivot} (hh : h ∈ Ioc (0:ℝ) 1) (hs : Small u h r)
    (hr : 0 ≤ r)
    (hw : ∀ᵐ x ∂Slide.segment, Integrable (fun t => spread u t x) (steps h) →
      h*w x^2 ≤ ∫ t, spread u t x ∂steps h) :
    ‖w‖ ≤ 2*r := by
  have hi := spread_prod hh hs
  have he : h * ‖w‖^2 ≤ h * (2*r^2) := by
    rw [square,← integral_const_mul]
    refine le_trans ?_ (mass_bound hh hs)
    apply integral_mono_ae ((squared w).const_mul _) hi.integral_prod_right
    filter_upwards [hw,hi.prod_left_ae] with x hx hy
    exact hx hy
  apply le_of_sq_le_sq _ (by positivity)
  exact ((mul_le_mul_iff_right₀ hh.1).mp he).trans (by nlinarith [sq_nonneg r])

end UnitGrid

end NonLocalLib.Application.H7.OneSided

module

public import NonLocalLib.Application.H7SideHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coordinate product differs from its element mean by at most one cell width times the slope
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
open NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.I6.Graded.Cylinder

namespace Uniform
variable (G : Uniform ι h) (A : Reading L T e)

theorem center (C : Cell h) (u : Pivot) {d : ℝ}
    (he : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ C.set → u x = x*d)
    (hm : (∫ x in C.lo..C.hi, u x) = h*y) (hx : x ∈ C.set) :
    ‖x*d-y‖ ≤ h*‖d‖ := by
  have hp := C.width ▸ sub_pos.mpr C.lt
  have hid : h*(x*d-y) = ∫ z in C.lo..C.hi, x*d-u z := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (C.local_int _),hm,
      intervalIntegral.integral_const,smul_eq_mul,C.width,mul_sub]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← Real.norm_of_nonneg hp.le,← norm_mul,hid,Real.norm_of_nonneg hp.le]
  have hi : (∫ _z in C.lo..C.hi, h*‖d‖) = h*(h*‖d‖) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,C.width]
  apply le_trans _ hi.le
  apply intervalIntegral.norm_integral_le_of_norm_le C.lt.le _ intervalIntegrable_const
  filter_upwards [he] with z hz h'
  rw [hz h',← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith [h'.2,hx.1,C.width],by linarith [h'.1,hx.2,C.width]⟩) (norm_nonneg _)

omit [CompleteSpace H] in
theorem cell {v : X} (hv : A.J (L.d v) ∈ G.flat) :
    ‖G.rest A (L.x (L.d v))‖ ≤ h*‖L.d v‖ := by
  let u := A.J (L.x (L.d v))
  choose m hm he using fun j => G.mean_formula j u
  choose d hd using fun j => G.cellwise j hv
  have h₀ (j : ι) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (G.C j).set → u x = x*d j := by
    filter_upwards [ae_imp_of_ae_restrict (A.coord (L.d v)),hd j] with x hx hh h
    exact (hx ((G.C j).subset h)).trans (congrArg (x * ·) (hh h))
  rw [← A.J.norm_map,← A.J.norm_map (L.d v),G.read_rest]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [G.cover,ae_all_iff.mpr he,ae_restrict_of_ae (ae_all_iff.mpr hd),
    Lp.coeFn_sub u (G.mean u),A.coord (L.d v)] with x hx hm' hd' hs ha
  obtain ⟨j,hj⟩ := hx
  change ‖(u-G.mean u) x‖ ≤ _
  rw [hs,Pi.sub_apply,hm' j hj,show u x = _ from ha,hd' j hj]
  exact center (G.C j) u (h₀ j) (hm j) hj

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided

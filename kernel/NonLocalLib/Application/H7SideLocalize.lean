module

public import NonLocalLib.Application.H7SideCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interior variance is controlled by the two shifted squares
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

theorem Cell.localize (C : Cell h) (u : Pivot) (hx : x ∈ C.set)
    (hs : Integrable (fun t => spread u t x) (steps h)) :
    (∫ y in C.lo..C.hi, (u x-u y)^2) ≤ ∫ t, spread u t x ∂steps h := by
  have hf : Integrable (fun t => jump u t x) (steps h) := by
    apply hs.mono' ((jump_meas u).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    change ‖jump u t x‖ ≤ jump u t x + jump u t (x+t)
    rw [Real.norm_of_nonneg (jump_nn u t x)]
    exact le_add_of_nonneg_right (jump_nn _ _ _)
  have hg : Integrable (fun t => hop u t x) (steps h) := by
    apply hs.mono' ((hop_meas u).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    change ‖jump u t (x+t)‖ ≤ jump u t x + jump u t (x+t)
    rw [Real.norm_of_nonneg (jump_nn u t (x+t))]
    exact le_add_of_nonneg_left (jump_nn _ _ _)
  have hi := C.osc_int u (u x)
  have h₁ : uIcc C.lo x ⊆ uIcc C.lo C.hi := by
    rw [uIcc_of_le hx.1.le,uIcc_of_le C.lt.le]
    exact Icc_subset_Icc le_rfl hx.2
  have h₂ : uIcc x C.hi ⊆ uIcc C.lo C.hi := by
    rw [uIcc_of_le hx.2,uIcc_of_le C.lt.le]
    exact Icc_subset_Icc hx.1.le le_rfl
  unfold spread
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h₁) (hi.mono_set h₂),
    left_slice u C.first ⟨hx.1,hx.2.trans C.last⟩,
    right_slice u C.last ⟨C.first.trans_lt hx.1,hx.2⟩,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hx.1.le),
    intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),integral_add hf hg]
  exact add_le_add
    (integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl
      (show x-C.lo ≤ h by linarith [hx.2,C.width]))) (Eventually.of_forall
        (fun t => jump_nn u t x)) hf)
    (integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl
      (show C.hi-x ≤ h by linarith [hx.1,C.width]))) (Eventually.of_forall
        (fun t => jump_nn u t (x+t))) hg)

end UnitGrid

end NonLocalLib.Application.H7.OneSided

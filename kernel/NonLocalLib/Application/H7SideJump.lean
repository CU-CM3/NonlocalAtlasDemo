module

public import NonLocalLib.Application.H7SideUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical forward and backward masses of the interior translation differences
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

theorem jump_int (u : Pivot) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (jump u t) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  have hs : IntervalIntegrable (fun x => u x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (squared u)
  have h₁ : IntegrableOn (fun x => u x ^ 2) (Ioc t 1) :=
    hs.1.mono_set (Ioc_subset_Ioc ht.1 le_rfl)
  have h₂ : IntegrableOn (fun x => u (x-t) ^ 2) (Ioc t 1) := by
    have h := hs.comp_sub_right t
    rw [zero_add] at h
    exact h.1.mono_set (Ioc_subset_Ioc le_rfl (le_add_of_nonneg_right ht.1))
  have hm := (Lp.stronglyMeasurable u).measurable
  apply Integrable.mono' ((h₁.add h₂).const_mul (2:ℝ))
  · exact ((hm.sub (hm.comp (measurable_id.sub measurable_const))).pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [Pi.add_apply,Real.norm_of_nonneg (sq_nonneg (_:ℝ))]
  nlinarith only [sq_nonneg (u x+u (x-t))]

theorem hop_int (u : Pivot) (ht : t ∈ Icc (0:ℝ) 1) : Integrable (hop u t) :=
  (jump_int u ht).comp_add_right t

theorem same (u : Pivot) (ht : 0 ≤ t) :
    (∫ x, hop u t x ∂segment) = ∫ x, jump u t x ∂segment := by
  have hj : (∫ x, jump u t x ∂segment) = ∫ x, jump u t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    unfold jump
    apply Set.indicator_of_notMem
    exact fun h => hx ⟨ht.trans_lt h.1,h.2⟩
  have hh : (∫ x, hop u t x ∂segment) = ∫ x, hop u t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    unfold hop jump
    apply Set.indicator_of_notMem
    intro h
    exact hx ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [hh,hj]
  exact integral_add_right_eq_self _ _

end UnitGrid

end NonLocalLib.Application.H7.OneSided

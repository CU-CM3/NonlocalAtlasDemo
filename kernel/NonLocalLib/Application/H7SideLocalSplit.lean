module

public import NonLocalLib.Application.H7SideMeshMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a cell variance at an interior point into two translations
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

theorem left_slice (u : Pivot) (ha : 0 ≤ a₀) (hx : x ∈ Ioc a₀ 1) :
    (∫ y in a₀..x, (u x-u y)^2) = ∫ t in (0:ℝ)..x-a₀, jump u t x := by
  have he := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=x-a₀)
    (fun y => (u x-u y)^2) x
  rw [sub_sub_cancel,sub_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le (sub_nonneg.mpr hx.1.le)]
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton x
  filter_upwards [hn] with t ht h
  exact (Set.indicator_of_mem (show x ∈ Ioc t 1 from
    ⟨lt_of_le_of_ne (h.2.trans (sub_le_self _ ha)) ht,hx.2⟩)
    (fun y => (u y-u (y-t))^2)).symm

theorem right_slice (u : Pivot) (hb : b₀ ≤ 1) (hx : x ∈ Ioc 0 b₀) :
    (∫ y in x..b₀, (u x-u y)^2) = ∫ t in (0:ℝ)..b₀-x, hop u t x := by
  have he := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=b₀-x)
    (fun y => (u x-u y)^2) x
  rw [sub_add_cancel,zero_add] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr hx.2)]
  intro t ht
  change (u x-u (t+x))^2 = hop u t x
  rw [hop,jump,Set.indicator_of_mem (show x+t ∈ Ioc t 1 from
    ⟨by linarith [hx.1],by linarith [ht.2]⟩),add_sub_cancel_right,add_comm t x]
  ring

end UnitGrid

end NonLocalLib.Application.H7.OneSided

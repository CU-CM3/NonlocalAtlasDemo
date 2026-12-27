module

public import NonLocalLib.Application.N4MeshApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise constant interpolation at inball centres
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

namespace Grid

variable (M : Grid Ω R h)


def step (f : E → ℝ) (x : E) :=
  ∑ K ∈ M.cells, (interior K).indicator (fun _ => f (M.center K)) x

theorem step_value (hK : K ∈ M.cells) (hx : x ∈ interior K) :
    M.step f x = f (M.center K) := by
  unfold step
  rw [Finset.sum_eq_single_of_mem K hK,indicator_of_mem hx]
  intro J hJ hne
  have hj : x ∉ interior J :=
    fun h => Set.disjoint_left.mp (M.disjoint hJ hK hne) h hx
  exact indicator_of_notMem hj _

theorem step_zero (hx : ¬ ∃ K ∈ M.cells, x ∈ interior K) : M.step f x = 0 :=
  Finset.sum_eq_zero fun K hK => indicator_of_notMem (fun h => hx ⟨K,hK,h⟩) _

theorem step_p0 (f : E → ℝ) : M.P0 (M.step f) := by
  refine ⟨fun x hx => M.step_zero ?_,fun K hK =>
    ⟨_,fun x h => M.step_value hK h⟩⟩
  rintro ⟨K,hK,h⟩
  exact hx (M.inside K hK h)

theorem step_err (hf : Regular L B f) (hK : K ∈ M.cells) (hx : x ∈ interior K) :
    |f x-M.step f x| ≤ L*M.w K := by
  rw [M.step_value hK hx]
  exact (hf.lip _ _).trans (mul_le_mul_of_nonneg_left
    (M.diam K hK _ (interior_subset hx) _ (M.center_in hK)) hf.nn)

theorem step_approx [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Regular L B f)
    (ht : Test Ω f) (hh : 0 ≤ h) : Approx μ L B h f (M.step f) where
  meas := Finset.measurable_fun_sum M.cells fun _ _ =>
    measurable_const.indicator isOpen_interior.measurableSet
  bdd x := by
    by_cases hx : ∃ K ∈ M.cells, x ∈ interior K
    · obtain ⟨K,hK,hx⟩ := hx
      rw [M.step_value hK hx]
      exact hf.bdd _
    rw [M.step_zero hx,abs_zero]
    exact (abs_nonneg _).trans (hf.bdd 0)
  reach x hx := by
    obtain ⟨K,hK,hi⟩ := of_not_not (mt (M.step_zero (f := f) (x := x)) hx)
    rw [M.step_value hK hi] at hx
    exact ⟨M.center K,subset_closure hx,(M.diam K hK _ (interior_subset hi) _
      (M.center_in hK)).trans (M.fine K hK)⟩
  err := by
    filter_upwards [M.in_cells μ] with x hx
    by_cases h : x ∈ Ω
    · obtain ⟨K,hK,hi⟩ := hx h
      exact (M.step_err hf hK hi).trans (mul_le_mul_of_nonneg_left (M.fine K hK) hf.nn)
    rw [(M.step_p0 f).1 x h,ht.out h,sub_zero,abs_zero]
    exact mul_nonneg hf.nn hh

end Grid

end NonLocalLib.Application.N4.Conforming

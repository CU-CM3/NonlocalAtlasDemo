module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · One infinite sample with the prescribed finite-dimensional laws
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

abbrev Sequence := ℕ → UnitAddCircle

def iid : Measure Sequence := Measure.infinitePi fun _ : ℕ => law

scoped instance prob_iid : IsProbabilityMeasure iid := by unfold iid; infer_instance

def first (n : ℕ) (x : Sequence) (i : Fin n) := x i

theorem marginal (n : ℕ) : MeasurePreserving (first n) iid (sample law n) := by
  let I := Finset.range n
  let e : Fin n ≃ I :=
    ⟨fun i => ⟨i,Finset.mem_range.mpr i.isLt⟩,
      fun i => ⟨i,Finset.mem_range.mp i.property⟩,fun _ => rfl,fun _ => rfl⟩
  have hr : MeasurePreserving (I.restrict : Sequence → (I → UnitAddCircle))
      iid (Measure.pi (fun _ : I => law)) :=
    ⟨by fun_prop,Measure.infinitePi_map_restrict _⟩
  have hp := measurePreserving_piCongrLeft (fun _ : I => law) e
  exact (MeasurePreserving.symm _ hp).comp hr

theorem loc_injective : Function.Injective loc := by
  have hn : (↑((1:ℝ)/2) : UnitAddCircle) ≠ 0 := by
    intro he
    have hh := (AddCircle.norm_coe_eq_abs_iff (x:=1/2) 1 one_ne_zero).mpr (by norm_num)
    rw [he,norm_zero] at hh
    norm_num at hh
  rintro (_|_) (_|_) he
  · rfl
  · exact False.elim (hn he.symm)
  · exact False.elim (hn he)
  rfl

theorem one_null (x : UnitAddCircle) : law {x} = 0 := by
  rw [← closedBall_zero,law,AddCircle.volume_closedBall]
  norm_num

end NonLocalLib.Application.G7.Endpoint

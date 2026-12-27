module

public import NonLocalLib.Application.I6GradedGridCount
public import NonLocalLib.Application.I6GradedCellBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise constant controls on an almost everywhere disjoint cover
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable {s a b Y γ : ℝ} {d N M : ℕ} {h C A ρ : ℝ}
    {ι σ Z : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Z]
    {X F G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F}
    {U : Submodule ℝ F} {W : Submodule ℝ (Lp ℝ 2 ν)}
    {T : Board d h C N ι σ} {parts : ι → Set X}
namespace Cylinder

def controlSpace (ν : Measure X) (parts : ι → Set X) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {v | ∀ i, ∃ c : ℝ, ∀ᵐ x ∂ν.restrict (parts i), v x = c}
  zero_mem' := fun _ => ⟨0,(Lp.coeFn_zero ℝ 2 ν).filter_mono (ae_mono Measure.restrict_le_self)⟩
  add_mem' := by
    intro u v hu hv i
    obtain ⟨c,hc⟩ := hu i
    obtain ⟨e,he⟩ := hv i
    refine ⟨c+e,?_⟩
    filter_upwards [hc,he,(Lp.coeFn_add u v).filter_mono
      (ae_mono Measure.restrict_le_self)] with x ux vx h
    rw [h,Pi.add_apply,ux,vx]
  smul_mem' := by
    intro r u hu i
    obtain ⟨c,hc⟩ := hu i
    refine ⟨r*c,?_⟩
    filter_upwards [hc,(Lp.coeFn_smul r u).filter_mono
      (ae_mono Measure.restrict_le_self)] with x ux h
    rw [h,Pi.smul_apply,ux,smul_eq_mul]

structure Partition (ν : Measure X) (parts : ι → Set X) : Prop where
  measurable : ∀ i, MeasurableSet (parts i)
  positive : ∀ i, 0 < ν.real (parts i)
  cover : ∀ᵐ x ∂ν, ∃ i, x ∈ parts i
  unique : ∀ᵐ x ∂ν, ∀ i j, x ∈ parts i → x ∈ parts j → i = j

omit [Fintype ι] in
theorem Partition.controls [IsFiniteMeasure ν] (P : Partition ν parts) :
    Cells ν parts (controlSpace ν parts) := by
  refine ⟨P.measurable,P.positive,P.cover,?_,fun _ hv => hv⟩
  intro i
  have hm := (memLp_const (μ:=ν) (p:=2) (1:ℝ)).indicator (P.measurable i).nullMeasurableSet
  refine ⟨hm.toLp _,?_,hm.coeFn_toLp⟩
  intro j
  refine ⟨if i = j then 1 else 0,?_⟩
  apply (ae_restrict_iff' (P.measurable j)).mpr
  filter_upwards [hm.coeFn_toLp,P.unique] with x he hu hx
  have eq : x ∈ parts i ↔ i = j := ⟨fun h => hu i j h hx,fun h => h.symm ▸ hx⟩
  rw [he,Set.indicator_apply,eq]
  by_cases h : i = j <;> simp [h]

end Cylinder

end NonLocalLib.Application.I6.Graded

module
public import NonLocalLib.Kernel.PlaneEdges
public import NonLocalLib.Kernel.PlanarSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Producing disjoint measurable faces from half-space descriptions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}
variable {ι : Type*}

structure Walls (K : Set E) (ι : Type*) where
  normal : ι → E
  offset : ι → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  cell : ∀ x, x ∈ K ↔ ∀ i, offset i ≤ ⟪normal i,x⟫
  uniquePlanes : ∀ i j, i ≠ j →
    ∃ x, ⟪normal i,x⟫ = offset i ∧ ⟪normal j,x⟫ ≠ offset j

namespace Walls
variable (W : Walls K ι)

def plane (i : ι) := {x | ⟪W.normal i,x⟫ = W.offset i}
def face (i : ι) := K ∩ W.plane i

include W in
theorem closed : IsClosed K := by
  have heq : K = ⋂ i, {x | W.offset i ≤ ⟪W.normal i,x⟫} := by
    ext x; simp only [W.cell,mem_iInter,mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_const.inner continuous_id)

theorem plane_closed (i : ι) : IsClosed (W.plane i) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

variable [Fintype ι]

theorem active {x} (hx : x ∈ frontier K) : ∃ i, x ∈ W.face i := by
  have hk : x ∈ K := W.closed.closure_eq ▸ hx.1
  by_contra! he
  have hm : ∀ i, W.offset i < ⟪W.normal i,x⟫ := by
    intro i
    exact ((W.cell x).mp hk i).lt_of_ne fun hh => he i ⟨hk,hh.symm⟩
  let D := ⋂ i, {z | W.offset i < ⟪W.normal i,z⟫}
  have hd : IsOpen D := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hs : D ⊆ K := fun z hz => (W.cell z).mpr fun i => (show W.offset i < ⟪W.normal i,z⟫ from
    mem_iInter.mp hz i).le
  exact hx.2 (interior_maximal hs hd (mem_iInter.mpr hm))

variable [LinearOrder ι]

def owned (i : ι) := W.face i ∩ ⋂ j : {j // j < i}, (W.plane j.val)ᶜ

omit [Fintype ι] in
theorem ownership (i : ι) (x : E) :
    x ∈ W.owned i ↔ x ∈ W.face i ∧ ∀ j, x ∈ W.face j → i ≤ j := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,fun j hj => le_of_not_gt fun h => (mem_iInter.mp hy ⟨j,h⟩) hj.2⟩
  rintro ⟨hx,hy⟩
  exact ⟨hx,mem_iInter.mpr fun j h => j.property.not_ge (hy j.val ⟨hx.1,h⟩)⟩

variable [MeasurableSpace E] [BorelSpace E]

def faces : Faces K ι where
  n := W.normal
  level := W.offset
  piece := W.owned
  unit := W.unit
  member _ _ h := h.1.1
  plane _ _ h := h.1.2
  side i x hx := (W.cell x).mp hx i
  meas i := (W.closed.measurableSet.inter (W.plane_closed i).measurableSet).inter
    (MeasurableSet.iInter fun j : {j // j < i} => (W.plane_closed j.val).measurableSet.compl)
  cover x hx := by
    let I : Set ι := {i | x ∈ W.face i}
    obtain ⟨i,hi,hmin⟩ := Set.exists_min_image I id (Set.toFinite I) (W.active hx)
    refine ⟨i,(W.ownership i x).mpr ⟨hi,hmin⟩,?_⟩
    intro j hj
    obtain ⟨hm,hu⟩ := (W.ownership j x).mp hj
    exact le_antisymm (hu i hi) (hmin j hm)

#print axioms closed
#print axioms plane_closed
#print axioms active
#print axioms ownership

end Walls
end NonLocalLib.Kernel.Slicing

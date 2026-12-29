module
public import NonLocalLib.Kernel.PlaneParallel
public import NonLocalLib.Kernel.SliceShadow
public import NonLocalLib.Kernel.SliceCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting faces and projection signs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}
variable {ι : Type*}

/-- A partition of the frontier into measurable planar pieces.
Lower-dimensional ties can be assigned to either adjacent piece.
The sign convention is inward. -/
structure Faces (K : Set E) (ι : Type*) [MeasurableSpace E] where
  piece : ι → Set E
  n : ι → E
  level : ι → ℝ
  unit : ∀ i, ‖n i‖ = 1
  meas : ∀ i, MeasurableSet (piece i)
  member : ∀ i, piece i ⊆ K
  plane : ∀ i, ∀ x ∈ piece i, ⟪n i,x⟫ = level i
  side : ∀ i, ∀ x ∈ K, level i ≤ ⟪n i,x⟫
  cover : ∀ x ∈ frontier K, ∃! i, x ∈ piece i

namespace Faces
variable [MeasurableSpace E] (P : Faces K ι)

theorem low (i : ι) (z : Screen e) (hd : 0 < ⟪P.n i,e⟫)
    (hg : crossing e (P.n i) (P.level i) z ∈ P.piece i) :
    crossing e (P.n i) (P.level i) z = point e z (sInf (chord K e z)) := by
  let r := (P.level i - ⟪P.n i,z.val⟫)/⟪P.n i,e⟫
  have hr : r ∈ chord K e z := P.member i hg
  have hb (u) (hu : u ∈ chord K e z) : r ≤ u := by
    have h := P.side i (point e z u) hu
    rw [inner_point] at h
    exact (div_le_iff₀ hd).mpr (by linarith)
  have heq : sInf (chord K e z) = r :=
    le_antisymm (csInf_le ⟨r,hb⟩ hr) (le_csInf ⟨r,hr⟩ hb)
  rw [heq]
  rfl

theorem high (i : ι) (z : Screen e) (hd : ⟪P.n i,e⟫ < 0)
    (hg : crossing e (P.n i) (P.level i) z ∈ P.piece i) :
    crossing e (P.n i) (P.level i) z = point e z (sSup (chord K e z)) := by
  let r := (P.level i - ⟪P.n i,z.val⟫)/⟪P.n i,e⟫
  have hr : r ∈ chord K e z := P.member i hg
  have hb (u) (hu : u ∈ chord K e z) : u ≤ r := by
    have h := P.side i (point e z u) hu
    rw [inner_point] at h
    exact (le_div_iff_of_neg hd).mpr (by linarith)
  have heq : sSup (chord K e z) = r :=
    le_antisymm (csSup_le ⟨r,hr⟩ hb) (le_csSup ⟨r,hb⟩ hr)
  rw [heq]
  rfl

theorem nonparallel [Fintype ι] [FiniteDimensional ℝ E] [BorelSpace E] (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, ∀ i, ∀ t : ℝ,
      point e z t ∈ P.piece i → ⟪P.n i,e⟫ ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases h : ⟪P.n i,e⟫ = 0
  · filter_upwards [null_parallel (P.unit i) he h (P.level i)] with z hz
    exact fun t ht => False.elim (hz t (P.plane i _ ht))
  exact Eventually.of_forall (fun _ _ _ => h)

#print axioms low
#print axioms high
#print axioms nonparallel

end Faces
end NonLocalLib.Kernel.Slicing

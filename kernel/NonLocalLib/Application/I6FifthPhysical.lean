module

public import NonLocalLib.Application.I6GradedTensorCells
public import NonLocalLib.Application.I6GradedStrongCore
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A physical base mesh and its volume measure in I6
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

/-- The reference region is the physical cell itself. This representation
works for simplices and for convex cubical cells in every dimension. -/
def piece (T : Board d h C N ι σ) (i : ι) := (T.K i).R.cell

def body (T : Board d h C N ι σ) := ⋃ i, piece T i

def baseVol (T : Board d h C N ι σ) := volume.restrict (body T)

theorem piece_sub (T : Board d h C N ι σ) (i : ι) : piece T i ⊆ body T :=
  subset_iUnion (piece T) i

theorem compact_piece (T : Board d h C N ι σ) (i : ι) : IsCompact (piece T i) :=
  (T.K i).R.compact

theorem compact_body (T : Board d h C N ι σ) : IsCompact (body T) :=
  isCompact_iUnion (compact_piece T)

instance base_finite (T : Board d h C N ι σ) : IsFiniteMeasure (baseVol T) :=
  ⟨by rw [baseVol,Measure.restrict_apply_univ]
      exact (compact_body T).measure_lt_top⟩

/-- Geometric conditions only. The size parameter ρ is a common
volume scale, while C and N in the board concern patches. -/
structure Physical (T : Board d h C N ι σ) (A ρ : ℝ) : Prop where
  positive : 0 < ρ
  factor : 1 ≤ A
  local_id : ∀ i, EqOn (T.K i).loc id (piece T i)
  disjoint : Pairwise (fun i j => Disjoint (interior (piece T i)) (interior (piece T j)))
  lower : ∀ i, ρ ≤ A * volume.real (piece T i)
  upper : ∀ i, volume.real (piece T i) ≤ A * ρ

theorem ae_inner (T : Board d h C N ι σ) :
    ∀ᵐ x ∂(volume : Measure (Plane d)), ∀ i, x ∈ piece T i → x ∈ interior (piece T i) := by
  apply ae_all_iff.mpr
  intro i
  have h : volume (frontier (piece T i)) = 0 := (T.K i).R.convex.addHaar_frontier volume
  exact (interior_ae_eq_of_null_frontier h).mono fun _ he hx => he.mpr hx

theorem baseVol_open (T : Board d h C N ι σ) :
    baseVol T = volume.restrict (interior (body T)) := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_inner T] with x hxall
  refine ⟨fun hx => ?_, fun h => interior_subset h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact interior_mono (piece_sub T i) (hxall i hi)

theorem baseVol_piece (T : Board d h C N ι σ) (i : ι) :
    (baseVol T).restrict (piece T i) = volume.restrict (piece T i) := by
  rw [baseVol,Measure.restrict_restrict (compact_piece T i).measurableSet,
    inter_eq_left.mpr (piece_sub T i)]

theorem Physical.pairs (P : Physical T A ρ) :
    Pairwise (fun i j => AEDisjoint volume (piece T i) (piece T j)) := by
  intro i j hij
  have h₀ : ∀ᵐ x ∂volume, x ∉ piece T i ∩ piece T j := by
    filter_upwards [ae_inner T] with x hx
    exact fun h => Set.disjoint_left.mp (P.disjoint hij) (hx i h.1) (hx j h.2)
  simpa [AEDisjoint,ae_iff] using h₀

-- claim: I6-t5-16@1
/-- All closed cells are retained. Their interfaces have zero volume,
so they form an almost everywhere unique partition for the controls. -/
theorem Physical.partition (P : Physical T A ρ) :
    Cylinder.Partition (baseVol T) (piece T) := by
  refine ⟨fun i => (compact_piece T i).measurableSet,?_,?_,?_⟩
  · intro i
    rw [baseVol,Measure.real,Measure.restrict_apply (compact_piece T i).measurableSet,
      inter_eq_left.mpr (piece_sub T i)]
    exact (T.K i).R.pos
  · exact (ae_restrict_mem (compact_body T).measurableSet).mono fun _ hx => mem_iUnion.mp hx
  apply (ae_mono Measure.restrict_le_self)
  filter_upwards [ae_inner T] with x hx
  intro i j hi hj
  by_contra hij
  exact Set.disjoint_left.mp (P.disjoint hij) (hx i hi) (hx j hj)

#print axioms baseVol_open
namespace Physical
#print axioms partition
end Physical

end NonLocalLib.Application.I6.Graded.Fifth

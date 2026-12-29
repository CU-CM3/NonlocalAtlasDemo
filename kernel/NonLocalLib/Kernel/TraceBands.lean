module
public import NonLocalLib.Kernel.TraceFlatness
public import NonLocalLib.Kernel.JumpSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countably many Borel pieces with uniform trace separation and error control
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
variable {p q : F}
open TopologicalSpace
variable (R : RecordedTraces J u)

abbrev BandIndex := ℚ × ℚ × ℕ × ℕ × ℕ

def RecordedTraces.band (δ : ℝ) (i : BandIndex) : Set E :=
  {x | x ∈ J ∧ (0:ℝ) < i.1 ∧
    dist x (denseSeq E i.2.2.1) < (i.2.1:ℝ)/4 ∧
    dist (R.N x) (denseSeq E i.2.2.2.1) < δ/4 ∧
    dist (R.pos x) (denseSeq F i.2.2.2.2) < (i.1:ℝ) ∧
    2*(i.1:ℝ) < dist (R.neg x) (denseSeq F i.2.2.2.2) ∧
    capBound u x (R.N x) (R.pos x) (jumpTolerance E δ i.1) i.2.1 ∧
    capBound u x (-R.N x) (R.neg x) (jumpTolerance E δ i.1) i.2.1}

theorem RecordedTraces.band_borel (hu : Measurable u) (δ : ℝ) (i : BandIndex) :
    MeasurableSet (R.band δ i) := by
  exact R.borel.inter ((MeasurableSet.const _).inter
    ((measurableSet_lt (measurable_id.dist measurable_const) measurable_const).inter
    ((measurableSet_lt (R.normal.dist measurable_const) measurable_const).inter
    ((measurableSet_lt (R.plus.dist measurable_const) measurable_const).inter
    ((measurableSet_lt measurable_const (R.minus.dist measurable_const)).inter
      ((measurable_cap_bound hu measurable_id R.normal R.plus measurable_const _).inter
        (measurable_cap_bound hu measurable_id R.normal.neg R.minus measurable_const _)))))))

omit [BorelSpace F]

theorem RecordedTraces.band_bounded (δ : ℝ) (i : BandIndex) :
    Bornology.IsBounded (R.band δ i) :=
  (isBounded_ball (x:=denseSeq E i.2.2.1) (r:=(i.2.1:ℝ)/4)).subset (fun _ h => h.2.2.1)

theorem RecordedTraces.band_subset (δ : ℝ) (i : BandIndex) :
    R.band δ i ⊆ J := fun _ hx => hx.1

#print axioms RecordedTraces.band_borel
#print axioms RecordedTraces.band_bounded
#print axioms RecordedTraces.band_subset

end NonLocalLib.Kernel.Slicing

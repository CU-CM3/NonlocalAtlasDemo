module
public import NonLocalLib.Kernel.TraceRectifiability
public import NonLocalLib.Kernel.LocalTraces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectifiability and a simultaneous Borel orientation for jumps of locally restricted integrable maps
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

/-- The set itself, with no closure and no replacement by a line-based set,
has a Borel choice of traces and is covered up to surface null sets by
countably many disjoint tangent charts for that same normal. -/
theorem genuine_geometry [CompleteSpace F] {k : ℕ}
    (hd : finrank ℝ E = k+1) (ho : IsOpen D) (hi : IntegrableOn u D) :
    ∃ R : RecordedTraces (genuineJump D u) u, Oriented k (genuineJump D u) R.N := by
  obtain ⟨v,hm,hv,he⟩ := global_reading ho hi
  obtain ⟨R⟩ := record_jumps ho.measurableSet hm hv
  rw [genuineJump_congr ho he]
  refine ⟨⟨R.N,R.pos,R.neg,R.borel,R.normal,R.plus,R.minus,?_⟩,R.oriented hd hm hv⟩
  intro x hx
  obtain ⟨hn,hp,h1,h2⟩ := R.data x hx
  exact ⟨hn,hp,h1.congr_on ho hx.1 he.symm,h2.congr_on ho hx.1 he.symm⟩

#print axioms genuine_geometry

end NonLocalLib.Kernel.Slicing

module
public import NonLocalLib.Kernel.JumpGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous Borel choice of normal and both traces at every genuine jump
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

structure RecordedTraces (J : Set E) (u : E → F) where
  N : E → E
  pos : E → F
  neg : E → F
  borel : MeasurableSet J
  normal : Measurable N
  plus : Measurable pos
  minus : Measurable neg
  data : ∀ x ∈ J, ‖N x‖ = 1 ∧ pos x ≠ neg x ∧ capTrace u x (N x) (pos x)
    ∧ capTrace u x (-N x) (neg x)

theorem record_jumps [CompleteSpace F] (hd : MeasurableSet D) (hu : Measurable u)
    (hi : Integrable u volume) : Nonempty (RecordedTraces (genuineJump D u) u) := by
  let : StandardBorelSpace (jumpGraph D u) := (measurable_jump_graph hd hu hi).standardBorel
  let proj := fun s : jumpGraph D u => s.val.1
  have hm : MeasurableEmbedding proj :=
    (measurable_subtypeVal.fst).measurableEmbedding (jump_graph_unique hi)
  have he : range proj = genuineJump D u := jump_graph_range
  let g := fun s : jumpGraph D u => s.val.2
  let f := Function.extend proj g (fun _ => (0,0,0))
  have hf : Measurable f := hm.measurable_extend measurable_subtypeVal.snd measurable_const
  rw [← he]
  refine ⟨⟨fun x => (f x).1,fun x => (f x).2.1,fun x => (f x).2.2,hm.measurableSet_range,
    hf.fst,hf.snd.fst,hf.snd.snd,?_⟩⟩
  rintro _ ⟨s,rfl⟩
  have hp : f (proj s) = g s := hm.injective.extend_apply _ _ _
  rw [hp]
  exact s.property.2.2

#print axioms record_jumps

end NonLocalLib.Kernel.Slicing

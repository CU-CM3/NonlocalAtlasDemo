module
public import NonLocalLib.Kernel.UniqueCap
public import NonLocalLib.Kernel.BorelOrientation
public import NonLocalLib.Kernel.BorelCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The oriented trace relation is a Borel graph with singleton fibers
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

def genuineJump (D : Set E) (u : E → F) : Set E :=
  {x ∈ D | ∃ (n : E) (p m : F), ‖n‖ = 1 ∧ p ≠ m ∧ capTrace u x n p ∧ capTrace u x (-n) m}

def jumpGraph (D : Set E) (u : E → F) : Set (E × E × F × F) :=
  {s | s.1 ∈ D ∧ s.2.1 ∈ orientedSide E ∧ ‖s.2.1‖ = 1 ∧ s.2.2.1 ≠ s.2.2.2 ∧
    capTrace u s.1 s.2.1 s.2.2.1 ∧ capTrace u s.1 (-s.2.1) s.2.2.2}

theorem measurable_jump_graph (hd : MeasurableSet D) (hu : Measurable u)
    (hi : Integrable u volume) : MeasurableSet (jumpGraph D u) := by
  have hx : Measurable (fun s : E × E × F × F => s.1) := measurable_fst
  have hn : Measurable (fun s : E × E × F × F => s.2.1) := measurable_snd.fst
  have hp : Measurable (fun s : E × E × F × F => s.2.2.1) := measurable_snd.snd.fst
  have hm : Measurable (fun s : E × E × F × F => s.2.2.2) := measurable_snd.snd.snd
  exact (hd.preimage hx).inter (((measurable_orientedSide E).preimage hn).inter
    ((measurableSet_eq_fun hn.norm measurable_const).inter
      ((measurableSet_eq_fun hp hm).compl.inter
      ((measurable_cap_trace hu hi hx hn hp).inter (measurable_cap_trace hu hi hx hn.neg hm)))))

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
theorem jump_graph_range : range (fun s : jumpGraph D u => s.val.1) = genuineJump D u := by
  ext x
  constructor
  · rintro ⟨⟨⟨z,n,p,b⟩,hz,_,hn,he,hp,hb⟩,rfl⟩
    exact ⟨hz,n,p,b,hn,he,hp,hb⟩
  · rintro ⟨hx,n,p,b,hn,he,hp,hb⟩
    rcases unit_orientation hn with ho | ho
    · exact ⟨⟨(x,n,p,b),hx,ho,hn,he,hp,hb⟩,rfl⟩
    · exact ⟨⟨(x,-n,b,p),hx,ho,by simpa using hn,he.symm,hb,by simpa using hp⟩,rfl⟩

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
theorem jump_graph_unique (hi : Integrable u volume) :
    Function.Injective (fun s : jumpGraph D u => s.val.1) := by
  rintro ⟨⟨x,n,p,b⟩,_,hs,hn,hpb,hp,hb⟩ ⟨⟨y,m,q,c⟩,_,ht,hm,_,hq,hc⟩ (h : x = y)
  change n ∈ orientedSide E at hs
  change m ∈ orientedSide E at ht
  subst y
  have he : n ≠ -m := fun h => unique_orientation ht (h ▸ hs)
  have hv : p = q := capTrace.unique_nonopposite hi hp hq hn hm he
  have hw : n = m := by
    by_contra hh
    exact hpb (hv.trans (capTrace.unique_nonopposite hi hb hq (by simpa using hn) hm
      (fun h => hh (neg_injective h))).symm)
  subst m q
  have hu : b = c := capTrace.unique_same hi hb hc (by simpa using hn)
  subst c; rfl

#print axioms measurable_jump_graph
#print axioms jump_graph_range
#print axioms jump_graph_unique

end NonLocalLib.Kernel.Slicing

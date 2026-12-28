module

public import NonLocalLib.Application.H5PathPreSample
public import NonLocalLib.Application.H5PathConditionedMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Recovering the conditional mark from the compensator

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1717–1720.
DOI 10.1214/13-AOP905.
The two predictable sums in (A.9) have the same intensity after
multiplying back by the tail. This gives the conditional mark law,
without assuming that law as a restart rule.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def RawJumps (F : Flow X) (P : Measure (Path X)) (du : Measure ℝ≥0) (K : JumpLaw X) : Prop :=
  ∀ Z, MeasurableSet[predictable F] Z → Compensates P du K Z

def atJump (s : ℝ) (g : Probe X) (p : Path X) :=
  g (tip true s p,increment (epoch s p) p)

def pending (s : ℝ) (B : Set (Path X)) :=
  B ∩ {p | (tip true s p).2 < s}

theorem pending_meas (s : ℝ) (hb : MeasurableSet B) : MeasurableSet (pending s B) :=
  hb.inter (measurableSet_lt ((tip_meas true).comp
    (measurable_const.prodMk measurable_id)).snd measurable_const)

theorem RawJumps.crossing_cost (h : RawJumps F P du K)
    (hp : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 ≤ s) (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ C) (hm : MeasurableSet B)
    (hz : MeasurableSet[predictable F] Z) (he : ∀ p, (p,epoch s p) ∈ Z ↔ p ∈ B) :
    (∫ p in pending s B, atJump s g p ∂P) =
      ∫ p, ∫ u, if (p,u) ∈ Z ∧ (sample true u p).2 < s then
        sumAt K s g (sample true u p) else 0 ∂du ∂P := by
  refine Eq.trans ?_ ((h _ hz).selected hp hg hb)
  rw [← integral_indicator (pending_meas s hm)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change (pending s B).indicator (atJump s g) p = _
  rw [indicator]
  exact if_congr (and_congr (he p).symm Iff.rfl) rfl rfl

theorem RawJumps.pending_equal (h : RawJumps F P du K) (hK : Marks K)
    (hp : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 ≤ s) (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ C) (hm : MeasurableSet B)
    (hB : MeasurableSet[early F (epoch s)] B) :
    (∫ p in pending s B, atJump s g p ∂P) =
      ∫ p in pending s B, inferMark K s g (tip true s p) ∂P := by
  obtain ⟨Z,hz,he⟩ := trace_of_early hB
  let G : Probe X := fun z => inferMark K s g z.1
  have hG : Measurable G := (hK.meas_infer s hg).comp measurable_fst
  have hC : ∀ z, |G z| ≤ C := fun _ => hK.infer_bound hb _ _
  change _ = ∫ p in pending s B, atJump s G p ∂P
  rw [h.crossing_cost hp hg hb hm hz he,h.crossing_cost hp hG hC hm hz he]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  split
  · next h₁ => exact (hK.restore h₁.2 g).symm
  rfl

#print axioms RawJumps.pending_equal

end NonLocalLib.Application.H5Path

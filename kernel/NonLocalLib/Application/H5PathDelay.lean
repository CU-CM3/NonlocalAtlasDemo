module

public import NonLocalLib.Application.H5PathFixedLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Visibility of finitely many observations after stopping

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
An event known at U remains known at U+b. Observing any finite
number of post-stop coordinates up to b also gives an event there.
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


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

def delay (U : Path X → ℝ≥0) (b : ℝ≥0) := fun p => U p + b

def onward (U : Path X → ℝ≥0) (p : Path X) := future (U p) p

theorem onward_meas (h : Measurable U) : Measurable (onward U) :=
  future_meas.comp (h.prodMk measurable_id)

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.delay_stop (hu : Usual F P) (hs : Stopping F U) (b : ℝ≥0) :
    Stopping F (delay U b) := by
  intro u
  rcases le_or_gt b u with hb|hb
  · have he : {p | delay U b p ≤ u} = {p | U p ≤ u-b} := by
      ext p
      simp only [delay,mem_ofPred_eq,le_tsub_iff_right hb]
    rw [he]
    exact hu.increasing tsub_le_self _ (hs _)
  have he : {p | delay U b p ≤ u} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p h => hb.not_ge (le_add_self.trans h)
  rw [he]
  exact (F u).measurableSet_empty

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Sees.later (hb : Sees F U B) (hs : Stopping F V) (hlt : ∀ p, U p ≤ V p) :
    Sees F V B := by
  intro u
  have he : B ∩ {p | V p ≤ u} = (B ∩ {p | U p ≤ u}) ∩ {p | V p ≤ u} := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,(hlt p).trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]
  exact (hb u).inter (hs u)

theorem Usual.future_strip (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (hs : Stopping F U)
    (hi : ∀ i ∈ I, i ≤ u) (hd : ∀ i, MeasurableSet (D i)) :
    MeasurableSet[stopped F (delay U u) (hu.delay_stop hs u)] (onward U ⁻¹' strip I D) := by
  have he : onward U ⁻¹' strip I D =
      ⋂ i ∈ I, (fun p => sample false (delay U i p) p) ⁻¹' D i := by
    ext p
    simp only [strip,mem_preimage,Set.mem_pi,Finset.mem_coe,mem_iInter,delay,onward,future]
  rw [he]
  apply MeasurableSet.biInter I.countable_toSet
  intro i h
  have ht := hu.delay_stop hs i
  have hm := hu.time_meas ht
  exact ⟨(sample_meas false).comp (hm.prodMk measurable_id) (hd i),
    (hu.sampled ha hr ht hm (hd i)).later (hu.delay_stop hs _) fun _ =>
      add_le_add_right (hi _ h) _⟩

#print axioms Usual.future_strip

end NonLocalLib.Application.H5Path

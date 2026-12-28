module

public import NonLocalLib.Application.H5PathPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · From operational to physical observations

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1715–1717.
DOI 10.1214/13-AOP905.
On {T ≤ t, E(t) ≤ u} one has E(T) ≤ u. This implication and
completion transfer the raw observation in the reverse direction.
Together with the rational approximation argument this identifies
the two stopped sigma fields.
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


omit [ProperSpace X] [BorelSpace X] in
theorem Usual.physical_of_seen (hu : Usual F P) (hr : ∀ᵐ p ∂P, Regular p)
    (h : Optional F T) (hb : MeasurableSet B) (hs : Sees F (run T) B) :
    Known F T B := by
  intro t u
  have hd := h t u
  apply hu.null _ _ _ ((hs u).inter hd)
  · exact ((hb.inter (measurableSet_le (h.ambient hu) measurable_const)).inter
      (measurableSet_le (epoch_meas.comp (measurable_const.prodMk measurable_id)) measurable_const))
  filter_upwards [hr] with p hp
  simp only [mem_inter_iff,mem_ofPred_eq,mem_univ,true_and]
  exact ⟨fun hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.2.2⟩,fun hx =>
    ⟨⟨hx.1.1,(hp.mono hx.1.2).trans hx.2⟩,hx.1.2,hx.2⟩⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.identify (hu : Usual F P) (hr : ∀ᵐ p ∂P, Regular p)
    (h : Optional F T) :
    physical F T h = stopped F (run T) (hu.stops hr (h.ambient hu) h) := by
  apply le_antisymm
  · intro B hB
    change Known F T B at hB
    exact ⟨hB.ambient hu,hu.lift hr (h.ambient hu) (hB.ambient hu) hB⟩
  exact fun _ hB => hu.physical_of_seen hr h hB.1 hB.2

#print axioms Usual.identify

end NonLocalLib.Application.H5Path

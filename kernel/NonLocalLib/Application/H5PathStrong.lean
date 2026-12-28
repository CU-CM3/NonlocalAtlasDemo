module

public import NonLocalLib.Application.H5PathProductLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The raw strong Markov property from Feller tests

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
The premise quantifies only over deterministic operational instants
and functions in C₀. This establishes the stopped, mixed path tests
used by the two physical-time Markov proofs.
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

theorem FixedTests.strong [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p) :
    MarkovTest F P L := by
  intro U hs m hm hobs B hB g hg hb
  obtain ⟨C,hb⟩ := hb
  let : Info X := Subtype.instMeasurableSpace
  have hp : @Measurable _ _ (Subtype.instMeasurableSpace : Info X) m id := fun _ hd => hm _ hd
  have ht := hu.time_meas hs
  have := hc.reloads hL ht
  have he : ∀ D, MeasurableSet[m] D →
      ((P.restrict B).restrict (id ⁻¹' D)).map (onward U) =
        mixed ((P.restrict B).restrict (id ⁻¹' D)) (reload hL ht) := by
    intro D hD
    rw [preimage_id,Measure.restrict_restrict (hm _ hD)]
    exact h.restart hc hL hu ha hr hs ⟨hm _ (hD.inter hB),hobs _ (hD.inter hB)⟩
  refine (product_test (mY:=m) hp (onward_meas ht) he hg hb).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hr] with p hp'
  change (∫ w, g (p,w) ∂L (sample false (U p) p)) = _
  rw [hp'.after]

#print axioms FixedTests.strong

end NonLocalLib.Application.H5Path

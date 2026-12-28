module

public import NonLocalLib.Application.H5PathSameStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Post-stop paths and the restarted path kernel

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Uniqueness of finite path laws turns one-step Feller identities into
an equality of measures on the full cylinder sigma field.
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

theorem FixedTests.restart [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hs : Stopping F U) (hb : MeasurableSet[stopped F U hs] B) :
    (P.restrict B).map (onward U) = mixed (P.restrict B) (reload hL (hu.time_meas hs)) := by
  have hm := hu.time_meas hs
  have := hc.reloads hL hm
  have he : ∀ p, Evolves A (reload hL hm p) :=
    fun p => (hc.laws (sample false (U p) p)).markov
  exact (h.after hu ha hr hs hb).unique (mixture_evolves he) (hc.common_initial hL hm _)

#print axioms FixedTests.restart

end NonLocalLib.Application.H5Path

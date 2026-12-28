module

public import NonLocalLib.Application.H5PathNoPredictable
public import NonLocalLib.Application.H5PathTent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Quasi-left continuity from the Feller process

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Use the countable family of tent functions to identify the left
approach value with the true terminal state on a single event of
probability one.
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

variable {W : ℕ → Path X → ℝ≥0}

open TopologicalSpace

theorem FixedTests.quasi [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p) : Quasi F P := by
  intro W V hs hv hw
  have he : ∀ᵐ p ∂P, ∀ n, tent (denseSeq (X × ℝ) n) (arriving W 0 p) =
      tent (denseSeq (X × ℝ) n) (look V 0 p) :=
    ae_all_iff.mpr fun _ => h.no_discrepancy hc hL hu ha hr hs hv hw _
  filter_upwards [hr,hw,he] with p hp hx hq
  have ht := hp.ascend (W:=W) (V:=V) hx 0
  rw [tent_separates hq] at ht
  simpa only [look,add_zero,hp.after] using ht

#print axioms FixedTests.quasi

end NonLocalLib.Application.H5Path

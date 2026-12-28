module

public import NonLocalLib.Application.H5PathFixedLag
public import NonLocalLib.Application.H5PathAugmented
public import NonLocalLib.Application.H5PathCylinderTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Feller tests on the augmented filtration

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
At a fixed positive approximation to the observation time the test
can use a natural representative of the event. Right continuity
and bounded convergence then remove the approximation.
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

omit [ProperSpace X] in
theorem Governs.right_tests (h : Governs A z P) (hr : ∀ᵐ p ∂P, Regular p) :
    FixedTests (augmented P) A P := by
  have := h.prob
  intro u b B hB g
  have h₁ := read_integral (U:=fun _ => u) measurable_const hr B b g
  have h₂ := read_integral (U:=fun _ => u) measurable_const hr B 0 (A.T b g)
  have he (n : ℕ) :
      (∫ p in B, g (readAt (fun _ => u) n b p) ∂P) =
        ∫ p in B, A.T b g (readAt (fun _ => u) n 0 p) ∂P := by
    have ht : u < timeAt false n u ∧ timeAt false n u < u+delta n :=
      time_bounds false n u
    obtain ⟨E,hE,hBE⟩ := hB.2 _ ht.1
    rw [Measure.restrict_congr_set hBE]
    simpa only [readAt,add_zero] using h.natural_tests _ b _ hE g
  have eq := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall he)) h₂
  simpa only [add_zero] using eq

#print axioms Governs.right_tests

end NonLocalLib.Application.H5Path

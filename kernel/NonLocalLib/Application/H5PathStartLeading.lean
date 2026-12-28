module

public import NonLocalLib.Application.H5PathStartwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Physical Markov identity for an indexed family

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709 and 1715–1717.
DOI 10.1214/13-AOP905.
The stopped sigma field and conditional expectation are taken under
the single initial distribution at hand. The operators compose via
restarts with the appropriate new starting law.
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


variable {J : X × ℝ → Flow X}

theorem Startwise.leading (hc : Canonical A L) (h : Startwise L J)
    (ho : Optional (J z) T)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hd : 0 ≤ d) :
    (∀ a s t : ℝ, a ≤ s → s ≤ t → ∀ x r, 0 ≤ r →
      H5RoundTwo.residual (start L false) a t (fun _ _ => 1) x r = 1 ∧
      H5RoundTwo.residual (start L false) a s (H5RoundTwo.residual (start L false) s t f) x r =
        H5RoundTwo.residual (start L false) a t f x r) ∧
    (L z)[(fun p => lags false (T p+d) f p) | physical (J z) T ho] =ᵐ[L z] predict L T d f ∧
    QuasiPair (J z) (L z) := by
  have hv := (h.usual z).observed (h.adapted z) (hc.regular z) ho
  refine ⟨fun _ _ _ ha hs x _ hr => h.residual hc hf hb ha hs x hr,?_,?_⟩
  · exact hv.condition hc h.meas (h.usual z) (h.raw z) hd hf hb
  exact (h.quasi z).lift (h.usual z) (hc.regular z)

#print axioms Startwise.leading

end NonLocalLib.Application.H5Path

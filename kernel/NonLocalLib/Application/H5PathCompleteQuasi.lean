module

public import NonLocalLib.Application.H5PathCompleteMarkov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Quasi-left continuity after augmentation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709 and 1715–1717.
DOI 10.1214/13-AOP905.
A countable family of observation times has representatives agreeing
simultaneously outside a single null set. The original increasing
sequence therefore inherits the limit statement.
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

variable {R : Path X → ℝ} {E : Set (Path X)}

def AlongOptional (F : Flow X) (P : Measure (Path X)) : Prop :=
  ∀ (S : ℕ → Path X → ℝ) (T : Path X → ℝ),
    (∀ n, Optional F (S n)) → Optional F T →
    (∀ᵐ p ∂P, Monotone (fun n => S n p) ∧ Tendsto (fun n => S n p) atTop (𝓝 (T p))) →
    ∀ᵐ p ∂P, Tendsto (fun n => pair false (S n p) p) atTop (𝓝 (pair false (T p) p))

omit [ProperSpace X] [BorelSpace X] in
theorem QuasiPair.completed (h : QuasiPair F P) (hu : Usual F P) :
    AlongOptional (completedFlow P F) P := by
  intro S T hs ht hm
  obtain ⟨R,hR,htr⟩ := hu.represent_time ht
  choose U hU he using fun n => hu.represent_time (hs n)
  have eq : ∀ᵐ p ∂P, ∀ n, S n p = U n p := ae_all_iff.mpr he
  have h₀ : ∀ᵐ p ∂P, Monotone (fun n => U n p) ∧ Tendsto (fun n => U n p) atTop (𝓝 (R p)) := by
    filter_upwards [hm,htr,eq] with p hp hx hy
    simpa only [hx,hy] using hp
  have hh := h U R (fun n => ⟨(hU n).ambient hu,hU n⟩) (hR.ambient hu) hR h₀
  filter_upwards [hh,htr,eq] with p hp hx hy
  simpa only [hx,hy] using hp

theorem FellerData.augmented_quasi (h : FellerData A L J) (z : X × ℝ) :
    AlongOptional (completedFlow (L z) (J z)) (L z) :=
  ((h.raw.quasi z).lift (h.usual z) (h.regular z)).completed (h.usual z)

#print axioms FellerData.augmented_quasi

end NonLocalLib.Application.H5Path

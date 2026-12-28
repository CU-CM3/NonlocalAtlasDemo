module

public import NonLocalLib.Application.H5PathOptionalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Transfer of quasi-left continuity

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1717.
DOI 10.1214/13-AOP905.
Increasing approximations to T need not stay strictly below the
first-passage instant. The sequential version on the raw process
allows eventual equality and covers the flat intervals of E.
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

def Quasi (F : Flow X) (P : Measure (Path X)) :=
  ∀ (U : ℕ → Path X → ℝ≥0) (V : Path X → ℝ≥0),
    (∀ n, Stopping F (U n)) → Stopping F V →
    (∀ᵐ p ∂P, Monotone (fun n => U n p) ∧ Tendsto (fun n => U n p) atTop (𝓝 (V p))) →
    ∀ᵐ p ∂P, Tendsto (fun n => p (U n p)) atTop (𝓝 (p (V p)))

def QuasiPair (F : Flow X) (P : Measure (Path X)) :=
  ∀ (S : ℕ → Path X → ℝ) (T : Path X → ℝ),
    (∀ n, Measurable (S n) ∧ Optional F (S n)) → Measurable T → Optional F T →
    (∀ᵐ p ∂P, Monotone (fun n => S n p) ∧ Tendsto (fun n => S n p) atTop (𝓝 (T p))) →
    ∀ᵐ p ∂P, Tendsto (fun n => pair false (S n p) p) atTop (𝓝 (pair false (T p) p))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.lift_seq (hp : Regular p) {S : ℕ → Path X → ℝ}
    (hs : Monotone (fun n => S n p)) (ht : Tendsto (fun n => S n p) atTop (𝓝 (T p))) :
    Monotone (fun n => run (S n) p) ∧
    Tendsto (fun n => run (S n) p) atTop (𝓝 (run T p)) :=
  ⟨fun _ _ h => hp.mono (hs h),hp.toClock.continuous.continuousAt.tendsto.comp ht⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Quasi.lift (h : Quasi F P) (hu : Usual F P)
    (hr : ∀ᵐ p ∂P, Regular p) : QuasiPair F P := by
  intro S T hs ht ho he
  have hp := h (fun n => run (S n)) (run T)
    (fun n => hu.stops hr (hs n).1 (hs n).2) (hu.stops hr ht ho)
    (by
      filter_upwards [he,hr] with p hp hp'
      exact hp'.lift_seq hp.1 hp.2)
  filter_upwards [he,hr,hp] with p h₁ h₂ h₃
  simp only [pair,tip,h₂.after,Bool.false_eq_true,ite_false]
  exact h₃.fst_nhds.prodMk_nhds (h₃.snd_nhds.sub h₁.2)

#print axioms Quasi.lift

end NonLocalLib.Application.H5Path

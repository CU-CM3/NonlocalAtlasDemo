module

public import NonLocalLib.Application.H5PathCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Lifting the differential calculation from a core

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1703 and 1710–1711.
DOI 10.1214/13-AOP905.
An explicit sufficient condition for the generator identity in Theorem 4.1.
The graph-core hypothesis is recorded here, not inferred from the symbol.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X}

structure GraphCore (A : Action (Phase X)) (F : Coefficients X d) (D : Set (Phase X)) : Prop where
  stable : ∀ f ∈ D, ∀ c, translate c f ∈ D
  graph : ∀ f g, A.Graph f g ↔ ∃ a b : ℕ → Phase X,
    Tendsto a atTop (𝓝 f) ∧ Tendsto b atTop (𝓝 g) ∧
    ∀ n, a n ∈ D ∧ ∀ z, b n z = formula F (a n) z

omit [BorelSpace X] [ProperSpace X] in
theorem GraphCore.additive (h : GraphCore A F D) : Additive A := by
  intro c f g hg
  obtain ⟨a,b,ha,hb,hf⟩ := (h.graph f g).mp hg
  refine (h.graph _ _).mpr ⟨(translate c) ∘ a,(translate c) ∘ b,
    (translate c).continuous.continuousAt.tendsto.comp ha,
    (translate c).continuous.continuousAt.tendsto.comp hb,?_⟩
  intro n
  refine ⟨h.stable _ (hf n).1 c,?_⟩
  intro z
  rw [Function.comp_apply,Function.comp_apply,translate_eval,formula_shift,(hf n).2]

#print axioms GraphCore.additive

end NonLocalLib.Application.H5Path

module

public import NonLocalLib.Application.H5PathHomogeneous
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Translation of the differential and jump terms of (2.5)

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1703 and 1710–1711.
DOI 10.1214/13-AOP905.
Write both the first variations and the iterated spatial variations
as directional derivatives. The coefficients may depend on the position.
The truncation in the compensating linear term may depend on the mark.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {d : ℕ}

structure Coefficients (X : Type*) [MeasurableSpace X] (d : ℕ) where
  e : Fin d → X
  b : X → Fin d → ℝ
  γ : X → ℝ
  a : X → Fin d → Fin d → ℝ
  trunc : X × ℝ → Fin d → ℝ
  K : X → Measure (X × ℝ)

def partialAt (f : X × ℝ → ℝ) (z e : X × ℝ) := deriv (fun r : ℝ => f (z + r • e)) 0

def formula (F : Coefficients X d) (f : X × ℝ → ℝ) (z : X × ℝ) :=
  (∑ i, F.b z.1 i * partialAt f z (F.e i,0)) +
  F.γ z.1 * partialAt f z (0,1) +
  (1/2:ℝ) * (∑ i, ∑ j, F.a z.1 i j *
    partialAt (fun y => partialAt f y (F.e j,0)) z (F.e i,0)) +
  ∫ q, f (z+q) - f z - (∑ i, F.trunc q i * partialAt f z (F.e i,0)) ∂F.K z.1

omit [NormedSpace ℝ X] [MeasurableSpace X] in
theorem translate_add (c : ℝ) (z q : X × ℝ) :
    move c (z+q) = move c z + q := by
  apply Prod.ext
  · rfl
  exact add_right_comm _ _ _

omit [MeasurableSpace X] in
theorem partial_shift (f : X × ℝ → ℝ) (c : ℝ) (z e : X × ℝ) :
    partialAt (fun y => f (move c y)) z e = partialAt f (move c z) e := by
  simp only [partialAt,translate_add]

theorem formula_shift (F : Coefficients X d) (f : Phase X) (c : ℝ) (z : X × ℝ) :
    formula F (translate c f) z = formula F f (move c z) := by
  have he : ⇑(translate c f) = (fun y => f (move c y)) := rfl
  unfold formula
  rw [he]
  simp only [partialAt,translate_add]
  rfl

#print axioms formula_shift

end NonLocalLib.Application.H5Path

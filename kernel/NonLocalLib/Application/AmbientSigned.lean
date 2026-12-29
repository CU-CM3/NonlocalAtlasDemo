module
public import NonLocalLib.Application.AmbientRadon
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed derivatives and their total variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X]
  {U : Set X} {L : (X → ℝ) → ℝ} {C : ℝ}

theorem Charges.pos_finite (m : Charges U C) : IsFiniteMeasure m.pos := by
  constructor
  have hh := m.budget
  rw [_root_.add_apply] at hh
  exact lt_of_le_of_lt (le_of_add_le_left hh) ENNReal.ofReal_lt_top

theorem Charges.neg_finite (m : Charges U C) : IsFiniteMeasure m.neg := by
  constructor
  have hh := m.budget
  rw [_root_.add_apply] at hh
  exact lt_of_le_of_lt (le_of_add_le_right hh) ENNReal.ofReal_lt_top

def Charges.signed (m : Charges U C) : SignedMeasure X := by
  let := m.pos_finite
  let := m.neg_finite
  exact m.pos.toSignedMeasure - m.neg.toSignedMeasure

theorem Charges.value (m : Charges U C) {A : Set X} (hA : MeasurableSet A) :
    m.signed A = m.pos.real A - m.neg.real A := by
  let := m.pos_finite
  let := m.neg_finite
  exact Measure.toSignedMeasure_sub_apply hA

theorem Charges.dominated (m : Charges U C) :
    m.signed.totalVariation ≤ m.pos + m.neg := by
  let := m.pos_finite
  let := m.neg_finite
  rw [SignedMeasure.totalVariation_eq_variation,Charges.signed]
  refine VectorMeasure.variation_sub_le.trans ?_
  simp

theorem Charges.mass (m : Charges U C) :
    m.signed.totalVariation univ ≤ ENNReal.ofReal C :=
  (m.dominated univ).trans m.budget

theorem Charges.interior (m : Charges U C) :
    m.signed.totalVariation Uᶜ = 0 :=
  le_antisymm ((m.dominated Uᶜ).trans_eq m.inside) bot_le

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- This representation states both the action on every C¹ test and
the value on every Borel set. The measures are extended by zero. -/
def Represents (U : Set X) (L : (X → ℝ) → ℝ) (σ : SignedMeasure X) : Prop :=
  ∃ C : ℝ, ∃ m : Charges U C, σ = m.signed ∧
    ∀ φ, TestOn U φ → L φ = (∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg

variable [BorelSpace X] [LocallyCompactSpace X]

theorem Cost.signed (a : Cost U L C) (hu : MeasurableSet U) :
    ∃ σ : SignedMeasure X, Represents U L σ ∧
      σ.totalVariation univ ≤ ENNReal.ofReal C ∧ σ.totalVariation Uᶜ = 0 := by
  obtain ⟨m,h⟩ := a.represent hu
  exact ⟨m.signed,⟨C,m,rfl,h⟩,m.mass,m.interior⟩

#print axioms Charges.pos_finite
#print axioms Charges.neg_finite
#print axioms Charges.value
#print axioms Charges.dominated
#print axioms Charges.mass
#print axioms Charges.interior
#print axioms Cost.signed

end NonLocalLib.Application.BoundedTest

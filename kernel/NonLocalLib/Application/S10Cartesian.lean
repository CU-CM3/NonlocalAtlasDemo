module

public import NonLocalLib.Application.S10Coercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S10 · Uniform bound for the collocation operator

The nonnegative multiplier is computed on the aliased frequencies.
Both norms in the conclusion are spatial norms of reconstructed fields.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S10.Stability
open Real MeasureTheory Set Filter NonLocalLib.Kernel.SupportedShift

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ν : Measure (Frequency d)} {u Au : X} {R D : ℝ}

def spatial (v : Space d → ℝ) := Real.sqrt (massSq volume v)

def xiAt (h : Frequency d) (ξ : Frequency d) (j : Alias d) : Space d :=
  WithLp.toLp 2 (fun i => (ξ i + 2*π*(j i : ℝ)) / h i)

def symbol (μ : Measure (Space d)) (h : Frequency d) (F : Frequency d → ℝ)
    (ξ : Frequency d) (j : Alias d) :=
  F ξ * ∫ z, 1 - cos (inner ℝ z (xiAt h ξ j)) ∂μ

-- claim: S10-result-1@2
/-- Theorem 4.1 under explicit Fourier representation hypotheses.
The constant d(2/π)^(8d)/(R+D)^2 is independent of the individual
mesh spacings and the actual horizon within the common upper bound D. -/
theorem cartesian (μ : Measure (Space d)) (h : Frequency d) (_mesh : ∀ i, 0 < h i)
    (hd : 0 < d) (hR : 0 < R) (hD : 0 ≤ D)
    (v y : Space d → ℝ) (hz : u = 0 → spatial v = 0)
    (F G : Frequency d → ℝ) (pos : ∀ ξ, 0 ≤ F ξ)
    (pin : Parseval ν F ‖u‖ (spatial v)) (pout : Parseval ν G ‖Au‖ (spatial y))
    (hs : ∀ ξ, Summable (aliasRow (symbol μ h F) 1 ξ))
    (hi : ∀ k ∈ ({1,2} : Set ℕ), Integrable
      (fun ξ => ∑' j, aliasRow (symbol μ h F) k ξ j) ν)
    (gal : Physical μ v R D (spatial v) (∫ ξ, ∑' j, aliasRow (symbol μ h F) 2 ξ j ∂ν))
    (coll : (∫ ξ, ∑' j, aliasRow (symbol μ h F) 1 ξ j ∂ν) = inner ℝ u Au) :
    0 < cBound d R D * (floorFactor d)^2 ∧
    cBound d R D * (floorFactor d)^2 * spatial v ≤ spatial y := by
  have hw (ξ) (j) : 0 ≤ symbol μ h F ξ j :=
    mul_nonneg (pos ξ) (integral_nonneg fun z => sub_nonneg.mpr (cos_le_one _))
  have c : 0 < cBound d R D := by unfold cBound; positivity
  exact ⟨mul_pos c (pow_pos (floor_pos d) _), transfer c.le (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hz pin pout hw hs hi (coercivity gal hR hD) coll⟩

#print axioms cartesian
end NonLocalLib.Application.S10.Stability

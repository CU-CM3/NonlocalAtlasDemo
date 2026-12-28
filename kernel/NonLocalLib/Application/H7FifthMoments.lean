module

public import NonLocalLib.Application.H7FifthCells

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The exact L1 weights as moments of the common measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue
variable {j k m n : ℕ}

theorem cell_weight (ha : 0 < α) (ha' : α < 1) (j : ℕ) :
    (∫ s, s^(α-2)*cellMass j s ∂positiveLine) = betaNorm α*b α j := by
  have he := integral_integral_swap (cell_prod ha ha' j)
  have hf : (∫ s, ∫ t, cellKernel α t s ∂cell j ∂positiveLine) =
      ∫ s, s^(α-2)*cellMass j s ∂positiveLine :=
    integral_congr_ae (positive_ae.mono fun _ hs => cell_right hs j α)
  have hg : (∫ t, ∫ s, cellKernel α t s ∂positiveLine ∂cell j) =
      ∫ t, t^(-α)*Gamma α ∂cell j :=
    integral_congr_ae ((cell_pos j).mono fun _ ht => cell_left ha ht)
  rw [← hf,← he,hg,integral_mul_const,cell_mean ha',← mass_b ha',betaNorm]
  ring

theorem cellMass_integrable (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (j : ℕ) :
    Integrable (cellMass j) (spectrum α τ) := by
  have hh : Integrable (fun s => s^(α-2)*cellMass j s) positiveLine :=
    (cell_prod ha ha' j).integral_prod_right.congr
      (positive_ae.mono fun _ hs => cell_right hs j α)
  apply spectrum_integrable ha ha' ht (hh.const_mul (normalization α τ))
  intro s _
  rw [smul_eq_mul,density,mul_assoc]

-- claim: H7-t4-1@1
/-- The positive measure used on the contour reproduces each Gamma-normalized
L1 coefficient exactly, including the first cell. -/
theorem exact_moment (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (j : ℕ) :
    (∫ s, cellMass j s ∂spectrum α τ) = b α j / τ^α := by
  have he : ∀ s : ℝ, 0 < s →
      density α τ s • cellMass j s = normalization α τ * (s^(α-2)*cellMass j s) :=
    fun _ _ => by rw [density,smul_eq_mul,mul_assoc]
  rw [spectrum_integral ha ha' ht he,integral_const_mul,cell_weight ha ha',normalization]
  have hn := betaNorm_pos ha ha'
  have hp := Real.rpow_pos_of_pos ht α
  field_simp

#print axioms exact_moment

end NonLocalLib.Application.H7.Fifth

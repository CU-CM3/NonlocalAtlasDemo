module

public import NonLocalLib.Application.E6ColumnProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A unit-trace minimizer and its positive normalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

theorem dual_ne (hσ : σ ∈ Ioo (0:ℝ) 2) : dualVector hσ ≠ 0 := by
  intro he
  have h := dual_pair hσ seed
  rw [he,inner_zero_left,seed,Height.sample_zero] at h
  norm_num at h

def cost (hσ : σ ∈ Ioo (0:ℝ) 2) := (‖dualVector hσ‖^2)⁻¹

theorem cost_pos (hσ : σ ∈ Ioo (0:ℝ) 2) : 0 < cost hσ :=
  inv_pos.mpr (pow_pos (norm_pos_iff.mpr (dual_ne hσ)) _)

/-- The energy minimizer with trace one. Its pairing with every
smooth profile recovers the boundary value up to the same cost. -/
def unit (hσ : σ ∈ Ioo (0:ℝ) 2) : Fiber := (-cost hσ) • dualVector hσ

theorem unit_mem (hσ : σ ∈ Ioo (0:ℝ) 2) : unit hσ ∈ profile hσ :=
  (profile hσ).smul_mem _ (dual_mem hσ)

theorem unit_pair (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) :
    inner ℂ (unit hσ) (column hσ p) = ((cost hσ * p.val 0 : ℝ) : ℂ) := by
  rw [unit,scalar,inner_smul_left,Complex.conj_ofReal,dual_pair,← Complex.ofReal_mul,neg_mul_neg]

theorem unit_norm (hσ : σ ∈ Ioo (0:ℝ) 2) : ‖unit hσ‖^2 = cost hσ := by
  have h := norm_pos_iff.mpr (dual_ne hσ)
  rw [unit,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,cost]
  field_simp

theorem cost_minimum (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) :
    cost hσ * (p.val 0)^2 ≤ ‖column hσ p‖^2 := by
  have h := sq_le_sq.mpr (show |⟪unit hσ,column hσ p⟫| ≤ |‖unit hσ‖*‖column hσ p‖| from
    (abs_real_inner_le_norm _ _).trans (le_abs_self _))
  rw [re_inner,unit_pair,Complex.ofReal_re,mul_pow,mul_pow,unit_norm] at h
  exact le_of_mul_le_mul_left (by rw [← mul_assoc,← sq];exact h) (cost_pos hσ)

#print axioms cost_minimum

end Column

end NonLocalLib.Application.E6Continue

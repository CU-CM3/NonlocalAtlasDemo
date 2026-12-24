module

public import NonLocalLib.Kernel.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · One-dimensional nearest-neighbor normalization

Seleson, Du and Parks, accepted manuscript of 12 July 2016, §3.3,
equation (20) and the calculation on pp. 9–10.
https://doi.org/10.1016/j.cma.2016.07.039

Here the horizon equals the grid spacing h. The same nonzero volume V
is used on each side and in the material normalization. The sign in the
paper's balance equation is the opposite of `Moments.pair`.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N12

open NonLocalLib.Kernel NonLocalLib.Kernel.Moments

/-- Right half of the continuum second moment in (20). -/
def normalizer (h α : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..h, ξ ^ (2 - α)

/-- Discrete material constant times the nearest-neighbor contribution.
The factor V appears once in each discretization. -/
def balance (K h α V : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  K / (h ^ (2 - α) * V) *
    ((u (x + h) - 2 * u x + u (x - h)) / h ^ α) * V

variable {h α V : ℝ}

theorem normalizerEq (hα : α < 3) :
    normalizer h α = h ^ (3 - α) / (3 - α) := by
  rw [normalizer, integral_rpow (Or.inl (by linarith : -1 < 2 - α)),
    show 2 - α + 1 = 3 - α by ring, Real.zero_rpow (sub_pos.mpr hα).ne', sub_zero]

theorem normalizerPositive (hh : 0 < h) (hα : α < 3) : 0 < normalizer h α := by
  rw [normalizerEq hα]
  exact div_pos (Real.rpow_pos_of_pos hh _) (sub_pos.mpr hα)

/-- The single-pair second moment is the discretized denominator of (20). -/
theorem pairMoment (hh : 0 < h) (V α : ℝ) :
    moment 2 {()} (fun _ => V / h ^ α) (fun _ => h) = h ^ (2 - α) * V := by
  rw [moment, Quadrature.eval, Finset.sum_singleton, Real.rpow_sub hh, Real.rpow_two]
  ring

theorem balanceAsNormalized (hh : 0 < h) (K α V : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    balance K h α V u x =
      -K * normalized {()} (fun _ => V / h ^ α) (fun _ => h) u x := by
  rw [balance, normalized, pairMoment hh, stencil, Quadrature.eval, Finset.sum_singleton, pair]
  ring

/-- For a quadratic displacement the result is independent of the mesh size.
This follows from moment reproduction for general opposite-pair stencils. -/
theorem quadraticBalance (hh : 0 < h) (hV : V ≠ 0) (K α a b c x : ℝ) :
    balance K h α V (fun y => a * y ^ 2 + b * y + c) x = 2 * K * a := by
  have hm : moment 2 {()} (fun _ => V / h ^ α) (fun _ => h) ≠ 0 := by
    rw [pairMoment hh]
    exact mul_ne_zero (Real.rpow_pos_of_pos hh _).ne' hV
  have hp := normalized_cubic {()} (fun _ => V / h ^ α) (fun _ => h) x 0 a b c hm
  simp only [zero_mul, mul_zero, zero_add] at hp
  rw [balanceAsNormalized hh, hp]
  ring

-- claim: N12-result-3@1
/-- In the one-dimensional interior model of §3.3 with h = δ > 0 and α < 3,
the half-interval integral in (20) is positive. Using the same nonzero
neighbor volume in its one-node quadrature and in the two-neighbor balance
gives exactly K times the centered second difference for every displacement.
The pair is supplied on both sides of x. This calculation does not treat
boundary truncation, unequal volumes or the two-dimensional state model. -/
theorem weightCancellation (hh : 0 < h) (hα : α < 3) (hV : V ≠ 0)
    (K : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    0 < normalizer h α ∧
    balance K h α V u x = K * (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := by
  refine ⟨normalizerPositive hh hα, ?_⟩
  have hp := Real.rpow_pos_of_pos hh α
  rw [balanceAsNormalized hh, normalized, pairMoment hh, Real.rpow_sub hh, Real.rpow_two,
    stencil, Quadrature.eval, Finset.sum_singleton, pair]
  field_simp
  ring

#print axioms weightCancellation
#print axioms quadraticBalance

end NonLocalLib.Application.N12

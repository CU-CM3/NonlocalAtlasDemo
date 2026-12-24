module

public import NonLocalLib.Application.F1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F1 · A measurable lift of a single shrinking turn

Bourgain, Brezis and Mironescu (2002), pp. 77 and 79, (4) and Theorem 2.
The paper denotes the Gagliardo seminorm by double bars. The assertion
also holds with the nonnegative squared L² term added.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1Lifting
open MeasureTheory Real Set NonLocalLib.Kernel.PhaseChain
open scoped ENNReal

def phase (ε x : ℝ) :=
  if x ≤ 0 then 0 else
  if x < Real.exp (-1/ε) then 2 * π * x / Real.exp (-1/ε) else 2 * π

def squared (s : ℝ) (f : ℝ → ℝ) :=
  ∫⁻ x in Ioo (-1:ℝ) 1, ∫⁻ y in Ioo (-1:ℝ) 1,
    ENNReal.ofReal (|f x - f y| ^ 2 / |x-y| ^ (1 + 2*s))

private theorem phase_eq (ε x : ℝ) : phase ε x = ramp (Real.exp (-1/ε)) x := by
  have h := Real.exp_pos (-1/ε)
  unfold phase ramp
  split
  next hx => rw [max_eq_right hx, min_eq_left h.le, mul_zero]
  next hx =>
    rw [max_eq_left (le_of_not_ge hx)]
    split
    next h' => rw [min_eq_left h'.le]; ring
    next h' => rw [min_eq_right (le_of_not_gt h'), div_mul_cancel₀ _ h.ne']

private theorem squared_eq (ε : ℝ) (f : ℝ → ℝ) :
    squared ((1-ε)/2) f =
       ∫⁻ x in domain, ∫⁻ y in domain,
         ENNReal.ofReal (|y-x| ^ (ε-2) * (f y - f x)^2) := by
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [abs_sub_comm x y, abs_sub_comm (f x) (f y), sq_abs,
    show ε-2 = -(1 + 2*((1-ε)/2)) by ring, Real.rpow_neg (abs_nonneg _),
    div_eq_mul_inv, mul_comm]

-- claim: F1-t2@1
/-- With the phase prescribed piecewise on the open interval, every
measurable real lift obeys the same absolute lower estimate for the
seminorm (4) and for the corresponding full fractional Hilbert norm. -/
theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ f : ℝ → ℝ,
      AEMeasurable f (volume.restrict (Ioo (-1:ℝ) 1)) →
      (∀ᵐ x ∂volume.restrict (Ioo (-1:ℝ) 1),
        Complex.exp ((f x : ℂ) * Complex.I) = Complex.exp ((phase ε x : ℂ) * Complex.I)) →
      ENNReal.ofReal (c * ε ^ (-(1/2:ℝ))) ≤ (squared ((1-ε)/2) f)^(1/2:ℝ) ∧
      ENNReal.ofReal (c * ε ^ (-(1/2:ℝ))) ≤
        ((∫⁻ x in Ioo (-1:ℝ) 1, ENNReal.ofReal ((f x)^2)) +
          squared ((1-ε)/2) f)^(1/2:ℝ) := by
  obtain ⟨c, hc, h⟩ := F1.liftLowerBound
  refine ⟨c, hc, fun ε hε f hf he => ?_⟩
  simp only [phase_eq] at he
  rw [squared_eq]
  have hl := h ε hε f hf he
  exact ⟨hl, hl.trans (ENNReal.rpow_le_rpow (le_add_of_nonneg_left bot_le) (by norm_num))⟩

#print axioms lower

end NonLocalLib.Application.F1Lifting

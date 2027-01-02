module

public import NonLocalLib.Application.A7BallOdd
public import NonLocalLib.Application.A7BallPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The two vanishing moments remove every purely radial term
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ} {a : ℝ}

theorem residual_pair (a : ℝ) (hf : MemLp f 2 μ) (h₀ : (∫ x, f x ∂μ) = 0)
    (h₁ : (∫ x, q x*f x ∂μ) = 0) :
    bilinear (raw a) f f = 4 * bilinear squarePart f f + bilinear (linearPart a) f f := by
  let c := ∫ x, D a x*f x ∂μ
  have he (x) : applyRow (raw a) f x = c + (4 * applyRow squarePart f x + applyRow (linearPart a) f x) := by
    change K a f x = _
    rw [decompose a (mem_one hf),h₀,h₁]
    change _ = c + (4 * (∫ y, ⟪x,y⟫^2 * f y ∂μ) + ∫ y, linearPart a x y * f y ∂μ)
    unfold c
    ring
  have hi := mem_one hf
  have hs := (pair_fubini square_cont hi hi).1
  have hl := (pair_fubini (linear_cont a) hi hi).1
  have hh : Integrable (fun x =>
      4*(applyRow squarePart f x * f x) + applyRow (linearPart a) f x * f x) μ :=
    (hs.const_mul _).add hl
  unfold bilinear
  simp_rw [he,add_mul,mul_assoc (4:ℝ)]
  rw [integral_add (hi.const_mul c) hh,
    integral_add (hs.const_mul _) hl,integral_const_mul,integral_const_mul,h₀,mul_zero,zero_add]

theorem Tuned.remainder (ha : Tuned a) (hf : MemLp f 2 μ) (h₀ : (∫ x, f x ∂μ) = 0)
    (h₁ : (∫ x, q x*f x ∂μ) = 0) :
    bilinear (raw a) f f ≤ (49/50)*V*power f := by
  rw [residual_pair _ hf h₀ h₁,square_parity hf,linear_parity a hf,← power_split hf]
  linarith only [square_bound (even_mem hf),ha.linear_bound (odd_mem hf),
    mul_nonneg vol_pos.le (power_nonneg (evenPart f))]

def excessForm (a : ℝ) (f g : Space → ℝ) :=
  bilinear (raw a) f g - V*(∫ x, D a x*f x*g x ∂μ)

theorem Tuned.remainder_gap (ha : Tuned a) (hf : MemLp f 2 μ) (h₀ : (∫ x, f x ∂μ) = 0)
    (h₁ : (∫ x, q x*f x ∂μ) = 0) :
    excessForm a f f ≤ -(V/50)*power f := by
  have he (x) : D a x*f x*f x = D a x*f x^2 := by ring
  unfold excessForm
  simp_rw [he]
  linarith only [ha.remainder hf h₀ h₁,mul_le_mul_of_nonneg_left (power_le ha.pos.le hf) vol_pos.le]

end NonLocalLib.Application.A7.Threshold

module

public import NonLocalLib.Application.A7ThresholdRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The singular radial mode belongs to L²
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

def ψ (a : ℝ) (x : Space) := (q x-offset a)/D a x

variable {a : ℝ}

theorem inv_mem : MemLp (fun x => 1/q x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => 1/q x) μ :=
    (measurable_const.div q_cont.measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  simpa [div_pow] using inv2_int

theorem Tuned.vector (ha : Tuned a) : MemLp (ψ a) 2 μ := by
  have h₁ := ha.pos
  have h₂ := ha.offset_pos
  apply (inv_mem.const_mul ((1+offset a)/a)).mono'
  · unfold ψ
    exact ((q_cont.measurable.sub measurable_const).div (D_cont _).measurable).aestronglyMeasurable
  filter_upwards [regular] with x hx
  have hx' := hx.1
  rw [ψ,Real.norm_eq_abs,abs_div,abs_of_pos (D_pos h₁.le hx')]
  have h : |q x-offset a| ≤ 1+offset a := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hx',abs_of_pos h₂]
    exact add_le_add_left hx.2.le _
  change _ ≤ ((1+offset a)/a)*(1/q x)
  rw [show (1+offset a)/a*(1/q x) = (1+offset a)/(q x*a) by ring]
  rw [div_le_div_iff₀ (D_pos h₁.le hx') (mul_pos hx' h₁)]
  exact mul_le_mul h (by unfold D; nlinarith [sq_nonneg (q x)]) (by positivity) (by positivity)

theorem Tuned.balance (ha : Tuned a) : ∀ᵐ x ∂μ, D a x * ψ a x = q x-offset a := by
  filter_upwards [regular] with x hx
  exact mul_div_cancel₀ _ (D_pos ha.pos.le hx.1).ne'

theorem Tuned.mean (ha : Tuned a) : (∫ x, ψ a x ∂μ) = 0 := by
  have he : ψ a = fun x => q x^1/D a x - offset a*(q x^0/D a x) := by
    funext x
    unfold ψ
    ring
  rw [he,integral_sub (moment_int _ ha.pos.le) ((moment_int _ ha.pos.le).const_mul _),
    integral_const_mul]
  change I 1 a-offset a*I 0 a = 0
  rw [offset,div_mul_cancel₀ _ (I_pos _ ha.pos.le).ne',sub_self]

theorem Tuned.coefficient (ha : Tuned a) : (∫ x, q x * ψ a x ∂μ) = 5*V/14 := by
  have he : (fun x => q x * ψ a x) = fun x => q x^2/D a x - offset a*(q x^1/D a x) := by
    funext x
    unfold ψ
    ring
  rw [he,integral_sub (moment_int _ ha.pos.le) ((moment_int _ ha.pos.le).const_mul _),
    integral_const_mul]
  exact ha.exact_fit

end NonLocalLib.Application.A7.Threshold

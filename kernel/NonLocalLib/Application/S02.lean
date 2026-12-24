module

public import NonLocalLib.Kernel.Evolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity

/-! Du–Yang (2016), §3. Scalar estimates after testing the Galerkin equation. -/

public section
namespace NonLocalLib.Application.S02
open Set Real NonLocalLib.Kernel

-- claim: S02-theorem-4@2
/-- First estimate only. E = ‖u‖₂², Q = ∫u⁴. The last input is spatial Cauchy–Schwarz.
    The initial bound and the energy inequality must be supplied by the spectral system. -/
theorem massBound {T : ℝ} (hT : 0 ≤ T) (E : ℝ → ℝ)
    (hc : ContinuousOn E (Icc 0 T)) (hinit : E 0 ≤ 2 * π)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v Q : ℝ, HasDerivAt E v t ∧
      v ≤ 2 * (E t - Q) ∧ E t ^ 2 ≤ (2 * π) * Q) :
    E T ≤ 2 * π := by
  exact Evolution.logistic (by positivity) hT E hc hinit energy
#print axioms massBound

-- claim: S02-theorem-5@1
/-- E = e², e = ‖uδ - u₀‖₂. A accumulates the nonnegative consistency coefficient.
    A(T) ≤ M is an L¹-in-time input, uniform in N. No uniform pointwise bound is needed.
    Equal initial data and the accumulated residual give second order. Uniform K and M
    must still be justified in the original problem. -/
theorem secondOrder {T K M δ : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (e A : ℝ → ℝ) (hc : ContinuousOn (fun t => e t ^ 2) (Icc 0 T))
    (ha : ContinuousOn A (Icc 0 T)) (he0 : e 0 = 0) (ha0 : A 0 = 0) (hM : A T ≤ M)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v a : ℝ, HasDerivAt (fun s => e s ^ 2) v t ∧
      HasDerivAt A a t ∧ 0 ≤ a ∧ v ≤ 2 * K * e t ^ 2 + 2 * δ ^ 2 * a * e t) :
    e T ≤ exp ((2 * K * T + M) / 2) * δ ^ 2 := by
  exact Evolution.error (sq_nonneg δ) hT hK e A hc ha he0 ha0 hM energy
#print axioms secondOrder

end NonLocalLib.Application.S02

module

public import NonLocalLib.Kernel.SquareBarrier
public import NonLocalLib.Kernel.DampedEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential damping for square-integrable trajectories

An exponentially decreasing pointwise load and a uniform lower
bound for the damping give a time-dependent essential bound.
The equality case includes the exact resonant time factor.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SquareOrder

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real
open DampedResponse

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable [IsFiniteMeasure μ] {w v : ℝ → Lp ℝ 2 μ} {a b c d t : ℝ}

theorem damped (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : ∀ s, HasDerivAt w (v s) s) (h0 : ∀ᵐ x ∂μ, |w 0 x| ≤ d)
    (hf : ∀ s ∈ Ioc (0:ℝ) t, ∀ᵐ x ∂μ, ∃ A : ℝ, 0 ≤ A ∧ a ≤ A ∧
      |v s x + A*w s x| ≤ c * exp (-b*s)) :
    ∀ᵐ x ∂μ, |w t x| ≤ barrier a b c d t := by
  apply absolute ht hw (derivative a b c d)
  · rwa [initial]
  intro s hs
  filter_upwards [hf s hs] with x hx
  obtain ⟨A,hA,ha,h⟩ := hx
  have hp := nonneg a b hc hd hs.1.le
  have h' := mul_le_mul_of_nonneg_right ha hp
  rcases abs_le.mp h with ⟨hl,hr⟩
  constructor
  · intro h1
    linarith [mul_le_mul_of_nonneg_left h1.le hA]
  intro h2
  linarith [mul_le_mul_of_nonneg_left h2.le hA]

theorem two_rates (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : b ≤ a)
    (hw : ∀ s, HasDerivAt w (v s) s) (h0 : ∀ᵐ x ∂μ, |w 0 x| ≤ d)
    (hf : ∀ s ∈ Ioc (0:ℝ) t, ∀ᵐ x ∂μ, ∃ A : ℝ, 0 ≤ A ∧ a ≤ A ∧
      |v s x + A*w s x| ≤ c * exp (-b*s)) :
    ∀ᵐ x ∂μ, |w t x| ≤ (d+c*t)*exp (-b*t) ∧
      ∀ δ : ℝ, 0 < δ → b+δ ≤ a → |w t x| ≤ (d+c/δ)*exp (-b*t) := by
  filter_upwards [damped ht hc hd hw h0 hf] with x hx
  have h := broad hab hc hd ht
  exact ⟨hx.trans h.1,fun δ hδ hδ' => hx.trans (h.2 δ hδ hδ')⟩

#print axioms two_rates

end NonLocalLib.Kernel.SquareOrder

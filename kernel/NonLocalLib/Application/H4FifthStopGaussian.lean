module

public import NonLocalLib.Application.H4FifthStopGrid
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Characteristic functions of real Brownian increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → ℝ} {X : Ω × ℝ → ℝ} {t h a : ℝ}

open ProbabilityTheory

def phase (k x : ℝ) := Complex.exp ((↑(k*x) : ℂ)*Complex.I)

theorem phase_cont (k : ℝ) : Continuous (phase k) := by
  unfold phase
  fun_prop

theorem char_eq (k : ℝ) (hh : 0 ≤ h) :
    (∫ z, phase k z ∂gaussianReal 0 (2*h).toNNReal) = (↑(exp (-(k^2)*h)) : ℂ) := by
  have he : (∫ z, phase k z ∂gaussianReal 0 (2*h).toNNReal) =
      MeasureTheory.charFun (gaussianReal 0 (2*h).toNNReal) k := by
    rw [MeasureTheory.charFun_apply_real]
    simp only [phase,Complex.ofReal_mul]
  rw [he,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  rw [show ((↑((2*h).toNNReal)) : ℂ) = ↑(2*h) by
    exact congrArg Complex.ofReal (Real.coe_toNNReal (2*h) (by positivity))]
  push_cast
  ring

theorem phase_sum (k x y : ℝ) : phase k x * phase k (y-x) = phase k y := by
  rw [phase,phase,phase,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  congr 3
  ring

def observed (τ : Ω → ℝ) (X : Ω × ℝ → ℝ) (s : ℝ) (ω : Ω) :=
  (X (ω,s),if s < τ ω then (1:ℝ) else 0)

def increment (X : Ω × ℝ → ℝ) (s r : ℝ) (ω : Ω) := X (ω,r)-X (ω,s)

structure Brownian (P : Measure Ω) (τ : Ω → ℝ) (X : Ω × ℝ → ℝ) : Prop where
  measurable : Measurable X
  clock : Measurable τ
  positive : ∀ ω, 0 ≤ τ ω
  paths : ∀ᵐ ω ∂P, Continuous (fun r => X (ω,r))
  normal : ∀ s r, 0 ≤ s → s ≤ r →
    P.map (increment X s r) = gaussianReal 0 (2*(r-s)).toNNReal
  independent : ∀ s r, 0 ≤ s → s ≤ r →
    IndepFun (observed τ X s) (increment X s r) P

#print axioms char_eq
#print axioms phase_sum

end Stop

end NonLocalLib.Application.H4.Fifth

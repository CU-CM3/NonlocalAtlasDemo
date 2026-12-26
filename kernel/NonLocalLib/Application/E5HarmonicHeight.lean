module

public import NonLocalLib.Application.E5HarmonicMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Vertical energy in the half-space

For each horizontal frequency λ = 2π|ξ| the energy splits into the
boundary term λg(0)h(0) and the L² pairing of g′+λg with h′+λh.
All test profiles are compactly supported and may be nonzero at y = 0.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

abbrev vertical := (volume : Measure ℝ).restrict (Ioi 0)

structure Height where
  val : ℝ → ℝ
  smooth : ContDiff ℝ 1 val
  compact : HasCompactSupport val

namespace Height

variable (p q : Height)

def residual (a y : ℝ) := deriv p.val y + a*p.val y

theorem diff (y : ℝ) : HasDerivAt p.val (deriv p.val y) y :=
  (p.smooth.differentiable (by norm_num) y).hasDerivAt

theorem residual_ct (a : ℝ) : Continuous (p.residual a) :=
  (p.smooth.continuous_deriv le_rfl).add (continuous_const.mul p.smooth.continuous)

theorem residual_support (a : ℝ) : HasCompactSupport (p.residual a) :=
  p.compact.deriv.add (p.compact.mul_left (f := fun _ => a))

theorem product (q : Height) (a b : ℝ) :
    Integrable (fun y => p.residual a y * q.residual b y) vertical :=
  ((p.residual_ct a).mul (q.residual_ct b)).integrable_of_hasCompactSupport
    ((p.residual_support a).mul_right (f' := q.residual b))

theorem square (a : ℝ) : Integrable (fun y => p.residual a y ^ 2) vertical := by
  simp only [sq]
  exact p.product p a a

theorem int (p : Height) : Integrable (fun y => p.val y ^ 2) vertical := by
  simp only [sq]
  exact (p.smooth.continuous.mul p.smooth.continuous).integrable_of_hasCompactSupport
    (p.compact.mul_right (f' := p.val))

theorem deriv_int (p : Height) : Integrable (fun y => deriv p.val y ^ 2) vertical := by
  simpa only [residual,zero_mul,add_zero] using p.square 0

theorem energy (a : ℝ) :
    (∫ y, p.residual a y * q.residual a y ∂vertical) + a*(p.val 0*q.val 0) =
    (∫ y, deriv p.val y * deriv q.val y ∂vertical) +
      a^2 * ∫ y, p.val y * q.val y ∂vertical := by
  have hc := p.smooth.mul q.smooth
  have hk := p.compact.mul_right (f' := q.val)
  have hd : Integrable (deriv (fun y => p.val y * q.val y)) vertical :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv
  have h₁ : Integrable (fun y => deriv p.val y * deriv q.val y) vertical := by
    simpa only [residual,zero_mul,add_zero] using p.product q 0 0
  have h₂ : Integrable (fun y => p.val y * q.val y) vertical :=
    hc.continuous.integrable_of_hasCompactSupport hk
  have he : (fun y => p.residual a y * q.residual a y) =
      fun y => deriv p.val y * deriv q.val y + a^2 * (p.val y * q.val y) +
        a * deriv (fun z => p.val z * q.val z) y := by
    funext y
    rw [show (fun z => p.val z * q.val z) = p.val * q.val by rfl,
      ((p.diff y).mul (q.diff y)).deriv]
    unfold residual
    ring
  have h₃ : Integrable (fun y => deriv p.val y * deriv q.val y + a^2 * (p.val y * q.val y))
      vertical := h₁.add (h₂.const_mul _)
  rw [he,integral_add h₃ (hd.const_mul _),integral_add h₁ (h₂.const_mul _),
    integral_const_mul,integral_const_mul]
  have ht := HasCompactSupport.integral_Ioi_deriv_eq hc hk 0
  rw [show (∫ y, deriv (fun z => p.val z * q.val z) y ∂vertical) =
    -(p.val 0*q.val 0) from ht]
  ring

end Height

end NonLocalLib.Application.E5Harmonic

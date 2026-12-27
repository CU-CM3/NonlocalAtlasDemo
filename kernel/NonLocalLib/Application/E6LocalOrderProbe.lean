module

public import NonLocalLib.Application.E6LocalOrderScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence on compactly supported test functions to the classical negative Laplacian
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E]

open Laplacian

def op (σ : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  coefficient E σ * ∫ z, probe σ φ (z,x)

def localOp (φ : E → ℝ) (x : E) : ℝ :=
  (-(Δ (complexify φ)) x).re

theorem complex_op (hs : σ ∈ Ioo (0:ℝ) 2) (φ : E → ℝ) (x : E) :
    (op σ φ x : ℂ) = Fractional.laplace (σ / 2) (unitVector E) (complexify φ) x := by
  rw [op,coefficient_eq hs,Fractional.laplace,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_mul, Complex.ofReal_ofNat, ←integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [probe,Fractional.centered,weight_eq,Complex.ofReal_mul]
  congr 1
  simp only [second,Increment.second,Increment.diff,complexify,sub_eq_add_neg,
    neg_add_cancel_right,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem op_limit (hs : ∀ n, S n ∈ Ioo (0:ℝ) 2) (ht : Tendsto S atTop (𝓝 2))
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (x : E) :
    Tendsto (fun n => op (S n) φ x) atTop (𝓝 (localOp φ x)) := by
  have h : Tendsto (fun n => S n / 2) atTop (𝓝[<] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ht.div_const 2,
      Eventually.of_forall fun n => show S n / 2 < 1 by linarith [(hs n).2]⟩
  have h0 := (F7.fractionalEndpointLimits (unit_norm E) (complex_compact hk)
    (complex_smooth hd) x).2.2.comp h
  apply (Complex.continuous_re.continuousAt.tendsto.comp h0).congr'
  filter_upwards with n
  simp only [Function.comp_apply, ← complex_op (hs n),Complex.ofReal_re]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder

module

public import NonLocalLib.Application.E6LocalOrderJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real stationary equation for the classical porous medium flow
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
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

open Laplacian

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem op_real (hd : ContDiff ℝ ∞ φ) (x : E) :
    localOp φ x = -(Δ φ) x := by
  have hd' : ContDiff ℝ 2 φ := hd.of_le (by norm_num)
  have he : Δ (complexify φ) x = Complex.ofRealCLM ((Δ φ) x) :=
    (hd'.contDiffAt (x:=x)).laplacian_CLM_comp_left
      (l:=Complex.ofRealCLM)
  rw [localOp,he,Complex.neg_re]
  rfl

/-- The equation is v − h Δ(|v|^(m−1) v) = f, tested on real smooth
functions of compact support. The signed power is continuous at zero. -/
def PorousStep (m h : ℝ) (w v : E → ℝ) : Prop :=
  Integrable w ∧ Measurable w ∧ (∃ B > (0:ℝ), ∀ᵐ x, |w x| ≤ B) ∧
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, w x * φ x) - h * (∫ x, pressure m (w x) * (Δ φ) x) = ∫ x, v x * φ x

omit [Nontrivial E] in
theorem porous_iff : LocalStep m h w v ↔ PorousStep m h w v := by
  have ht (φ : E → ℝ) (hd : ContDiff ℝ ∞ φ) :
      localTest (pressure m ∘ w) φ = -(∫ x, pressure m (w x) * (Δ φ) x) := by
    rw [localTest,← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [op_real hd,Function.comp_apply,neg_mul,mul_comm]
  constructor
  · intro t
    refine ⟨t.finite,t.meas,t.cap,?_⟩
    intro φ hd hk
    have he := t.equation φ hd hk
    rw [ht _ hd] at he
    unfold E5Tests.dual at he
    linarith only [he]
  · rintro ⟨hi,hm,hb,hh⟩
    refine ⟨hi,hm,hb,?_⟩
    intro φ hd hk
    rw [ht _ hd]
    unfold E5Tests.dual
    linarith only [hh φ hd hk]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder

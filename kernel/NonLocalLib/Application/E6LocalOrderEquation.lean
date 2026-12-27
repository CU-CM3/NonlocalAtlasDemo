module

public import NonLocalLib.Application.E6LocalOrderApproach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of the stationary equation at the local endpoint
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
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

/-- For every compact smooth test, the pressure couples to the negative
classical Laplacian. The equation still makes sense for a zero step. -/
structure LocalStep (m h : ℝ) (w f : E → ℝ) : Prop where
  finite : Integrable w
  meas : Measurable w
  cap : ∃ B > (0:ℝ), ∀ᵐ x, |w x| ≤ B
  equation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    E5Tests.dual volume f φ - E5Tests.dual volume w φ =
      h * localTest (pressure m ∘ w) φ

theorem Approach.dual_limit (t : Approach m h M S H R)
    (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x)))
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Tendsto (fun n => E5Tests.dual volume (states R H u n) φ) atTop
      (𝓝 (E5Tests.dual volume w φ)) := by
  obtain ⟨A,ha,hb⟩ := E6StepMoment.bound u
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hk
  apply tendsto_integral_of_dominated_convergence (fun x => A*|φ x|)
    (fun n => (state_meas R H u n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (hi.abs.const_mul A)
  · intro n
    filter_upwards [(t.term n).cap ha.le hb] with x hx
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact hc.mono fun x hx => hx.mul_const (φ x)

theorem Approach.limit_step (t : Approach m h M S H R) (hw : Measurable w)
    (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    LocalStep m h w u.val := by
  refine ⟨t.limit_state hw hc,hw,?_,?_⟩
  · obtain ⟨A,ha,hb⟩ := E6StepMoment.bound u
    refine ⟨A,ha,?_⟩
    filter_upwards [hc,ae_all_iff.mpr (fun n => (t.term n).cap ha.le hb)] with x hx hy
    exact le_of_tendsto hx.abs (Eventually.of_forall hy)
  intro φ hd hk
  obtain ⟨B,_,hb⟩ := t.pressure_bound u
  apply tendsto_nhds_unique (tendsto_const_nhds.sub (t.dual_limit hc hd hk))
  have h₁ := order_limit (fun n => (t.term n).order) t.orders hd hk
    (t.pressure_meas u) hb (t.limit_pressure hc)
  apply (t.lengths.mul h₁).congr'
  exact Eventually.of_forall fun n => ((t.term n).equation u hd hk).symm

theorem Approach.subsolution (t : Approach m h M S H R) (u : bounded (volume : Measure E)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w, LocalStep m h w u.val ∧
      ∀ᵐ x, Tendsto (fun n => states R H u (j n) x) atTop (𝓝 (w x)) := by
  obtain ⟨j,hj,w,hw,hc⟩ := t.extract u
  exact ⟨j,hj,w,(t.subseq hj).limit_step (u := u) hw hc,hc⟩

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder

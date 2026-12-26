module

public import NonLocalLib.Application.E6VariationUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Identification of every pointwise resolvent limit

The varying pressure and the varying test response pass to the limit
simultaneously. Smooth tests identify the resulting finite-energy state.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

theorem System.equation (t : System m σ h J) (u : bounded (volume : Measure E))
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    E5Tests.dual volume u.val φ - E5Tests.dual volume (J h u).val φ =
      h * response σ (pressure m ∘ ((J h u).val : E → ℝ)) φ := by
  obtain ⟨P,hp⟩ := t.stationary h t.length u
  obtain ⟨Q,hq⟩ := E6EulerCore.smooth (μ := volume) t.order (coefficient_pos (E := E) t.order) hk hd
  obtain ⟨A,ha,hb⟩ := E6StepMoment.bound u
  have he := Entropy.stationary t.power hp φ hd hk Q hq
  have ht : Test (bond E σ) φ Q := ⟨hq,hk.exists_bound_of_continuous hd.continuous⟩
  rw [ht.subtract (L1.integrable_coeFn _) hp.finite,he,real_inner_smul_left]
  exact congrArg (h * ·) (response_eq t.order hd hk hp.power (t.pressure_cap ha.le hb) hq)

theorem Sequence.dual_limit (t : Sequence m σ h J M S H R)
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

theorem Sequence.identify (t : Sequence m σ h J M S H R) (hw : Measurable w)
    (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    w =ᵐ[volume] ((J h u).val : E → ℝ) := by
  obtain ⟨P,hp⟩ := t.limit_lift hw hc
  obtain ⟨B,_,hb⟩ := t.pressure_bound u
  have hw' := t.limit_state hw hc
  have hc' := t.limit_pressure hc
  have hB : ∀ᵐ x, |(pressure m ∘ w) x| ≤ B := by
    filter_upwards [hc',ae_all_iff.mpr hb] with x hx hx'
    exact le_of_tendsto hx.abs (Eventually.of_forall hx')
  refine t.limit.identify hw' hp ?_
  intro φ hd hk Q hq
  have hQ : Test (bond E σ) φ Q := ⟨hq,hk.exists_bound_of_continuous hd.continuous⟩
  rw [← hQ.subtract (L1.integrable_coeFn _) hw',real_inner_smul_left,
    response_eq t.limit.order hd hk hp hB hq]
  apply tendsto_nhds_unique (tendsto_const_nhds.sub (t.dual_limit hc hd hk))
  have h₁ := response_limit t.limit.order (fun n => (t.term n).order) t.orders hd hk
    (t.pressure_meas u) hb hc'
  apply (t.lengths.mul h₁).congr'
  exact Eventually.of_forall fun n => ((t.term n).equation u hd hk).symm

theorem Sequence.pointwise (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ x, Tendsto (fun n => states R H u (j n) x) atTop (𝓝 ((J h u).val x)) := by
  obtain ⟨j,hj,w,hw,hc⟩ := t.extract u
  refine ⟨j,hj,?_⟩
  filter_upwards [hc,(t.subseq hj).identify (u := u) hw hc] with x hx he
  rwa [← he]

end Variation

end Spectral

end NonLocalLib.Application.E6Continue

module

public import NonLocalLib.Application.E6VariationExtract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Lower semicontinuity with varying singular kernels

Fatou transfers the L¹ bound and the energy bound. The pressure need not
belong to ordinary L², only its jump gradient must be square integrable.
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

theorem energy_lift (hσ : σ ∈ Ioo (0:ℝ) 2) (hw : Measurable w)
    (hf : Integrable (form σ w w) (volume.prod volume)) :
    ∃ W, Lift (bond E σ) w W := by
  let c := coefficient E σ
  let D := fun z : E × E => ENNReal.ofReal (c * kernel σ z)
  have hc : 0 < c := coefficient_pos hσ
  have hd : Measurable D := by unfold D kernel radial; fun_prop
  have hd' : ∀ᵐ z ∂volume.prod volume, D z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun z => (inc w z)^2) (bond E σ) := by
    change Integrable _ ((volume.prod volume).withDensity D)
    apply (integrable_withDensity_iff_integrable_smul' hd hd').mpr
    apply (hf.const_mul c).congr
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [show D z = ENNReal.ofReal (c * kernel σ z) by rfl,ENNReal.toReal_ofReal
      (mul_nonneg hc.le (show 0 ≤ kernel σ z from rad_nn _ _)),smul_eq_mul]
    unfold form inc
    ring
  have hm : Measurable (inc w) :=
    (hw.comp measurable_fst).sub (hw.comp measurable_snd)
  have hm' := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  exact ⟨hm'.toLp _,hw,hm'.coeFn_toLp⟩

theorem Sequence.limit_state (t : Sequence m σ h J M S H R)
    (hw : Measurable w) (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    Integrable w := by
  have hf (n : ℕ) : Integrable (states R H u n) := L1.integrable_coeFn _
  have hc' := hc.mono fun _ hx => hx.abs
  have hi := (bounded_ae (fun n => (hf n).abs) (fun _ _ => abs_nonneg _)
    (fun n => (t.term n).size u) tendsto_const_nhds hw.norm hc').1
  exact hi.mono' hw.aestronglyMeasurable (Eventually.of_forall fun x => le_rfl)

theorem Sequence.limit_pressure (t : Sequence m σ h J M S H R)
    (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    ∀ᵐ x, Tendsto (fun n => powers M (states R H u) n x) atTop
      (𝓝 ((pressure m ∘ w) x)) :=
  hc.mono fun _ hx => pressure_limit t.limit.power t.exponents hx

theorem Sequence.limit_lift (t : Sequence m σ h J M S H R)
    (hw : Measurable w) (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    ∃ P, Power (bond E σ) m w P := by
  have hm := (pcontinuous t.limit.power).measurable.comp hw
  apply energy_lift t.limit.order hm
  obtain ⟨K,hi,hk⟩ := t.pressure_energy u
  refine (bounded_ae hi (fun _ _ => form_nonneg _ _) (K := fun _ => K) hk tendsto_const_nhds
    (form_meas hm hm σ) ?_).1
  have he := t.limit_pressure hc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z h₁ h₂
  have hr := radial_limit t.limit.order.1 (fun n => (t.term n).order.1) t.orders (z.1-z.2)
  exact ((h₁.sub h₂).mul (h₁.sub h₂)).mul hr

end Variation

end Spectral

end NonLocalLib.Application.E6Continue

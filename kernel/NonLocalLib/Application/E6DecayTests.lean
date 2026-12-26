module

public import NonLocalLib.Application.E6FurtherConservation
public import NonLocalLib.Application.E6ExtinctionFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Energy tests in a resolvent equation

The test identity for compact smooth functions extends to every
bounded L² test with finite difference form by the density argument.
In this step the rate is the undivided increment and the coupling
contains the time-step length.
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

theorem finite_form (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hp : Lift (bond E σ) φ P) (hq : Lift (bond E σ) ψ Q) :
    Integrable (form σ φ ψ) (volume.prod volume) ∧
      ⟪P,Q⟫ = coefficient E σ * E6Coercivity.cost (form σ φ ψ) volume := by
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  obtain ⟨hi,he⟩ := E6EulerSpatial.pairing hc hp hq
  simp only [formC,integral_const_mul] at hi he
  refine ⟨?_,he⟩
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp hi

theorem test_lift (hσ : σ ∈ Ioo (0:ℝ) 2) (hv : EnergyTest volume σ w) :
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
    apply (hv.2.2.const_mul c).congr
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [show D z = ENNReal.ofReal (c * kernel σ z) by rfl,ENNReal.toReal_ofReal
      (mul_nonneg hc.le (show 0 ≤ kernel σ z from rad_nn _ _)),smul_eq_mul]
    unfold form inc
    ring
  have hm : Measurable (inc w) :=
    (hv.1.comp measurable_fst).sub (hv.1.comp measurable_snd)
  have hm' := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  exact ⟨hm'.toLp _,hv.1,hm'.coeFn_toLp⟩

theorem extend_bounded (hσ : σ ∈ Ioo (0:ℝ) 2) {d : E → ℝ}
    (hid : Density.SmoothIdentity volume (bond E σ) d P)
    (hd : Integrable d) (hv : Lift (bond E σ) w Q)
    (hb : ∀ᵐ x, |w x| ≤ B) (hi : Integrable (fun x => (w x)^2)) :
    E5Tests.dual volume d w = ⟪P,Q⟫ := by
  let v := fun x => if |w x| ≤ B then w x else 0
  have hm : Measurable v := Measurable.ite
    (measurableSet_le hv.meas.norm measurable_const) hv.meas measurable_const
  have he : v =ᵐ[volume] w := hb.mono fun x hx => ite_eq_left hx
  have hκ : bond E σ ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
  have hl : Lift (bond E σ) v Q := by
    refine ⟨hm,?_⟩
    filter_upwards [hv.rep,E6TraceGraph.pairwise hκ he] with z hz he'
    rw [hz,inc,inc,he'.1,he'.2]
  have hB (x : E) : |v x| ≤ max B 0 := by
    unfold v
    split
    · exact le_trans (by assumption) (le_max_left _ _)
    rw [abs_zero]
    exact le_max_right _ _
  have hi' : Integrable (fun x => (v x)^2) := hi.congr
    (he.symm.mono fun _ hx => congrArg (·^2) hx)
  rw [← Density.spatial hσ (coefficient_pos hσ) hid hd hl hB hi']
  exact integral_congr_ae (he.symm.mono fun x hx => congrArg (d x * ·) hx)

#print axioms extend_bounded

end Spectral

end NonLocalLib.Application.E6Continue

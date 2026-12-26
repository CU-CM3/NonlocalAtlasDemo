module

public import NonLocalLib.Application.E6DecayTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Dissipation for the true Euler increment

The derivative variable in the elliptic energy estimate is exactly
the change at a step, with the factor h absorbed into the coefficient.
Convexity bounds the change in the p-moment by this tested increment.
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

variable {u v : bounded (volume : Measure E)}

theorem step_equation (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hs : E6Jump.Step volume (bond E σ) m h u.val v.val P) :
    E6Dissipation.Equation volume σ m (h * coefficient E σ) u.val
      ((u.val : E → ℝ) - (v.val : E → ℝ)) := by
  have hi := L1.integrable_coeFn v.val
  have hd := hs.finite.sub hi
  obtain ⟨B,_,hb⟩ := E6StepMoment.bound u
  refine ⟨(Lp.stronglyMeasurable u.val).measurable,hs.finite,hd,⟨B,hb⟩,
    (finite_form hσ hs.power hs.power).1,?_⟩
  have he : Density.SmoothIdentity volume (bond E σ)
      ((u.val : E → ℝ) - (v.val : E → ℝ)) (-(h • P)) := by
    intro φ hd' hk G hg
    obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hd'.continuous
    have ht : Test (bond E σ) φ G := ⟨hg,K,hK⟩
    have hq : E6Jump.Trace volume m φ := by
      apply finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le))
        (hd'.continuous.integrable_of_hasCompactSupport hk) (B := K)
      exact Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact hK x
    rw [← ht.subtract hs.finite hi,hs.equation _ _ ht hq,inner_neg_left]
  intro w hw hb'
  obtain ⟨M,hM⟩ := hb'
  obtain ⟨W,hW⟩ := test_lift hσ hw
  obtain ⟨hi',he'⟩ := finite_form hσ hs.power hW
  refine ⟨hi',?_⟩
  have hv := extend_bounded hσ he hd hW hM hw.2.1
  rw [inner_neg_left,real_inner_smul_left,he',← mul_assoc,← neg_mul] at hv
  exact hv

omit [Nontrivial E] in
theorem step_chain (hp : 1 < p) (u v : bounded (volume : Measure E)) :
    mass volume p u.val - mass volume p v.val ≤
      E6Dissipation.slope volume p u.val ((u.val : E → ℝ) - (v.val : E → ℝ)) := by
  have hpu := E6StepIteration.initial_finite hp.le u
  have hpv := E6StepIteration.initial_finite hp.le v
  obtain ⟨B,_,hB⟩ := E6StepMoment.bound u
  have hd := (L1.integrable_coeFn u.val).sub (L1.integrable_coeFn v.val)
  have he := sub_pos.mpr hp
  have hi : Integrable (fun x => (u.val x-v.val x) * pressure (p-1) (u.val x)) := by
    apply hd.mul_bdd (c := B^(p-1))
      ((pcontinuous he).measurable.comp (Lp.stronglyMeasurable u.val).measurable).aestronglyMeasurable
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs,Function.comp_apply,size he]
    exact Real.rpow_le_rpow (abs_nonneg _) hx he.le
  rw [mass,mass,← integral_sub hpu hpv,E6Dissipation.slope,← integral_const_mul]
  apply integral_mono (hpu.sub hpv) (hi.const_mul p)
  intro x
  have h := ImplicitFlow.support he (u.val x) (v.val x)
  rw [potential,potential,sub_add_cancel,← sub_div,div_le_iff₀ (zero_lt_one.trans hp)] at h
  simp only [Pi.sub_apply]
  exact h.trans_eq (by ring)

#print axioms step_chain

end Spectral

end NonLocalLib.Application.E6Continue

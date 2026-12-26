module

public import NonLocalLib.Application.E6ContinuePackets
public import NonLocalLib.Application.E6EulerSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The angular-frequency norm on the smooth core

The second application of Fubini is justified by the finite energy of
the lift. This prevents an equality of default integrals for functions
outside the relevant function spaces.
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

open E6EulerSpatial E6StepRows E6Coercivity E6Dissipation E6StepCut

variable {P : Energy (jumps (volume : Measure E) σ c)}

def physical (σ c : ℝ) (φ : E → ℝ) (z : E) :=
  c * radial (exponent E σ) z * ∫ y, (φ (y+z) - φ y)^2

theorem physical_int (hc : 0 < c) (hp : Lift (jumps volume σ c) φ P) :
    Integrable (physical σ c φ) ∧ ‖P‖^2 = ∫ z, physical σ c φ z := by
  let T := fun z : E × E => (z.1+z.2,z.2)
  have hT : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod volume volume
  have hv := hT.integrable_comp_of_integrable (pairing hc hp hp).1
  refine ⟨hv.integral_prod_left.congr ?_,?_⟩
  · refine Eventually.of_forall fun h => ?_
    rw [physical,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply,T,formC,form,kernel,exponent,add_sub_cancel_right]
    rw [add_comm h x]
    ring
  rw [← real_inner_self_eq_norm_sq,translate hc hp hp]
  simp only [physical,sq]

def integrand (σ c : ℝ) (φ : E → ℝ) (w : E × E) :=
  c * radial (exponent E σ) w.1 * (phase w.1 w.2 * packet φ w.2)

theorem joint_int (hc : 0 < c) (hp : Lift (jumps volume σ c) φ P)
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (integrand σ c φ) (volume.prod volume) := by
  have hm : Measurable (integrand σ c φ) := by
    have hm' := phase_cont (E := E)
    have hu := packet_cont hd hk
    exact (measurable_const.mul (measurable_fst.norm.pow_const _)).mul
      (hm'.measurable.mul (hu.measurable.comp measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun z => (increment hd hk z).1.const_mul
    (c * radial (exponent E σ) z),
    (physical_int hc hp).1.congr ?_⟩
  refine Eventually.of_forall fun z => ?_
  rw [physical,← (increment hd hk z).2,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  exact (Real.norm_of_nonneg (show 0 ≤ integrand σ c φ (z,ξ) from
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).symm

def spectral (σ : ℝ) (φ : E → ℝ) (ξ : E) := (2 * π * ‖ξ‖)^σ * packet φ ξ

variable [Nontrivial E] {G : Energy (jumps (volume : Measure E) σ (coefficient E σ))}

theorem energy_eq (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hg : Lift (jumps volume σ (coefficient E σ)) φ G)
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (spectral σ φ) ∧ ‖G‖ ^ 2 = ∫ ξ, spectral σ φ ξ := by
  let c := coefficient E σ
  have hc : 0 < c := coefficient_pos hσ
  let F := integrand σ c φ
  have hi := joint_int hc hg hd hk
  have he (ξ : E) : (∫ z, F (z,ξ)) = spectral σ φ ξ := by
    rw [spectral,← calibrated hσ ξ,symbol,← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [F,integrand,c]
    ring
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall he),?_⟩
  rw [(physical_int hc hg).2,← show (fun ξ => ∫ z, F (z,ξ)) = spectral σ φ from funext he,
    ← integral_prod_symm F hi,integral_prod F hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [F,integrand,integral_const_mul,physical,(increment hd hk z).2]

#print axioms energy_eq

end Spectral

end NonLocalLib.Application.E6Continue

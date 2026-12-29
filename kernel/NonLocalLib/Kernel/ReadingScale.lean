module
public import NonLocalLib.Kernel.ReadingDensity
public import NonLocalLib.Kernel.PulseVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The amplitude of smoothed readings on the scale of an axial window
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

theorem mass_to_pulse (hg : Integrable g volume) (hr : 0 < r)
    (hx : (∫ z in closedBall x (3*r), ‖g z‖) ≤ K * (3*r)^finrank ℝ E)
    (hy : y ∈ closedBall x (2*r)) (hM : 0 ≤ M)
    (hf : ∀ᵐ z ∂volume, z ∈ closedBall x (3*r) → |f z| ≤ ‖g z‖ * M) :
    |smoothScreen f hr y| ≤ rate E K * M := by
  let b := (2:ℝ)^finrank ℝ E / (r^finrank ℝ E * volume.real (ball (0:E) 1))
  have hv := unit_ball_positive E
  have hb : 0 ≤ b := by unfold b; positivity
  let A := closedBall x (3*r)
  have ht (z) (hp : pulse E hr (y-z) ≠ 0) : z ∈ A := by
    have he := (translated_test hr y).2 (subset_tsupport _ (show z ∈ Function.support _ from hp))
    exact mem_closedBall.mpr ((dist_triangle z y x).trans
      (by linarith [mem_closedBall.mp hy,mem_closedBall.mp he]))
  have hu : IntegrableOn (fun z => ‖g z‖ * (M*b)) A := (hg.norm.mul_const _).integrableOn
  rw [screen_value,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=A)
    (by intro z hz; rw [not_not.mp (fun h => hz (ht z h)),mul_zero]),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hu ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae hf] with z hz hf'
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pulse_bounds hr _).1,← mul_assoc]
    exact mul_le_mul (hf' hz) (pulse_bounds hr _).2 (pulse_bounds hr _).1 (by positivity)
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ M*b)).trans_eq ?_
  unfold b rate
  rw [mul_pow,show (6:ℝ) = 3*2 by norm_num,mul_pow]
  field_simp

#print axioms mass_to_pulse

end NonLocalLib.Kernel.Slicing

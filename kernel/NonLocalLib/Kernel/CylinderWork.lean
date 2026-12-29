module
public import NonLocalLib.Kernel.ProbeReadings
public import NonLocalLib.Kernel.UpperDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the axial derivative on a thin cylinder is uniform in its height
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

variable {g : Screen e → ℝ} {a b c s t M : ℝ} {y z : Screen e}

variable {v : E → ℝ} {L : ℝ}

theorem cylinder_cost (he : ‖e‖ = 1) (hr : 0 < r) (ht : closedBall c r ⊆ Ioo a b)
    (hg : ContDiff ℝ 1 g) (hsub : tsupport g ⊆ closedBall y s)
    (hgm : ∀ z, |g z| ≤ M)
    (hv : ∀ᵐ x ∂volume, |v x| ≤ L)
    (hi : Integrable (fun x => v x * fderiv ℝ (cylinder e g (probe c r)) x e) volume) :
    |∫ x, v x * fderiv ℝ (cylinder e g (probe c r)) x e| ≤
      volume.real (closedBall y s) * (L * M * hatCost) := by
  let f := fun x => v x * fderiv ℝ (cylinder e g (probe c r)) x e
  let A := closedBall y s
  let F := fun z : Screen e => ∫ t, f (point e z t)
  have hf := split_integrable he hi
  have hF : Integrable F volume := hf.integral_prod_right
  have heq (z : Screen e) (t : ℝ) : f (point e z t) =
      v (point e z t) * (g z * deriv (probe c r) t) := by
    unfold f
    exact congrArg (fun v' => v (point e z t) * v')
      (cylinder_derivative he (probeTest hr ht) hg z t)
  have hm := (frame_volume he).quasiMeasurePreserving.ae hv
  have hline : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t : ℝ ∂volume, |v (point e z t)| ≤ L := by
    have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hm)
    simpa only [Prod.swap_prod_mk,frame_apply] using h
  have hn : |∫ z, F z| ≤ ∫ z, A.indicator (fun _ => L * M * hatCost) z := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hF.norm ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall) ?_)
    filter_upwards [hline] with z hz
    by_cases h : z ∈ A
    · rw [indicator_of_mem h]
      apply le_trans (norm_integral_le_integral_norm _)
      have hq : Integrable (fun t => |deriv (probe c r) t|) volume :=
        ((probeTest hr ht).continuous.integrable_of_hasCompactSupport (probe_compact c hr).deriv).abs
      have hbound : ∀ᵐ t ∂volume, ‖f (point e z t)‖ ≤ L * M * |deriv (probe c r) t| := by
        filter_upwards [hz] with t ht'
        rw [heq,Real.norm_eq_abs,abs_mul,abs_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ht' (hgm z) (abs_nonneg _) ((abs_nonneg _).trans ht')) (abs_nonneg _)
      rw [← probe_cost c hr,← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hq.const_mul _) hbound
    · have hn : g z = 0 := not_not.mp fun h' => h (hsub (subset_tsupport _ h'))
      simp [F,heq,hn,h]
  rw [integral_indicator (show MeasurableSet A from measurableSet_closedBall),
    setIntegral_const,smul_eq_mul] at hn
  rw [split_integral he hi]
  exact hn

#print axioms cylinder_cost

end NonLocalLib.Kernel.Slicing

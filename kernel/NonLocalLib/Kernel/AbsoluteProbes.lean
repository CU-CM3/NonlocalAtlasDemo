module
public import NonLocalLib.Kernel.Trajectory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute continuity of Hilbert space observables
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T h C R B M N : ℝ} {x v f df : ℝ → H} {P F G : ℝ → ℝ}

omit [InnerProductSpace ℝ H] in
theorem ac_norm_sq (hv : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖^2) 0 T := by
  have h := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hv
  simpa only [Pi.mul_def,Function.comp_def,sq] using h.mul h

theorem ac_pair (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ⟪v t,x t⟫) 0 T := by
  have h := (((ac_norm_sq hv).add (ac_norm_sq hx)).sub
    (ac_norm_sq (hv.sub hx))).const_mul (1/2)
  refine h.congr ?_
  intro t _
  simp only [Pi.add_apply,Pi.sub_apply,norm_sub_sq_real]
  ring

theorem ac_path (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ContinuousOn v (Icc 0 T)) :
    AbsolutelyContinuousOnInterval x 0 T := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have h : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hT⟩)
  have hl : LipschitzOnWith ⟨D,h⟩ x (Icc 0 T) :=
    (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hx
      (fun t ht => hD t ht)
  rw [← uIcc_of_le hT] at hl
  exact hl.absolutelyContinuousOnInterval

theorem ac_growth (hF : AbsolutelyContinuousOnInterval F 0 T)
    (hh : h ∈ Icc 0 T) (hd : ∀ᵐ t ∂volume.restrict (Icc 0 h), C ≤ deriv F t) :
    h*C ≤ F h - F 0 := by
  have hf : AbsolutelyContinuousOnInterval F 0 h :=
    hF.mono (by rw [uIcc_of_le hh.1,uIcc_of_le (hh.1.trans hh.2)]; exact Icc_subset_Icc_right hh.2)
  have ha := intervalIntegral.integral_mono_ae_restrict hh.1
    (intervalIntegrable_const (c := C)) hf.boundedVariationOn.intervalIntegrable_deriv hd
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,hf.integral_deriv_eq_sub] at ha
  exact ha

#print axioms ac_norm_sq
#print axioms ac_pair
#print axioms ac_path
#print axioms ac_growth

end NonLocalLib.Kernel.Trajectory

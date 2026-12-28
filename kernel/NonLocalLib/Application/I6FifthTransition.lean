module

public import NonLocalLib.Application.I6FifthProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth scalar transition and first-derivative control
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}

open Real
open scoped ContDiff
abbrev χ := Real.smoothTransition

theorem cutoff_smooth : ContDiff ℝ (1+1) χ := Real.smoothTransition.contDiff

theorem cutoff_first : ContDiff ℝ 1 (deriv χ) := cutoff_smooth.deriv'

theorem cutoff_zero {t : ℝ} (ht : t < 0) :
    χ t = 0 ∧ deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
  have he : χ =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
    (gt_mem_nhds ht).mono fun _ h => smoothTransition.zero_of_nonpos h.le
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq,deriv_const],
    by rw [he.deriv.deriv_eq]; simp⟩

theorem cutoff_one {t : ℝ} (ht : 1 < t) : χ t = 1 ∧ deriv χ t = 0 := by
  have he : χ =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
    (lt_mem_nhds ht).mono fun _ h => smoothTransition.one_of_one_le h.le
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq,deriv_const]⟩

theorem cutoff_coefficient : ∃ M ≥ (0:ℝ), ∀ t, ‖deriv χ t‖ * |t+1| ≤ M := by
  have hc : Continuous (fun t => ‖deriv χ t‖ * |t+1|) :=
    cutoff_first.continuous.norm.mul (continuous_id.add continuous_const).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · rw [(cutoff_zero ht).2.1,norm_zero,zero_mul]
    exact le_max_left _ _
  rcases lt_or_ge 1 t with hs|hs
  · rw [(cutoff_one hs).2,norm_zero,zero_mul]
    exact le_max_left _ _
  exact (hM ⟨t,⟨ht,hs⟩,rfl⟩).trans (le_max_right _ _)

def rampArg (r : ℝ) (f : Field d) (x : Plane d) := r*f.u x-1

theorem ramp_cont (r : ℝ) (f : Field d) : Continuous (rampArg r f) :=
  (continuous_const.mul f.cont).sub continuous_const

theorem ramp_deriv (r : ℝ) (f : Field d) (x : Plane d) :
    HasFDerivAt (rampArg r f) (r • innerSL ℝ (f.grad x)) x :=
  ((f.first x).const_smul r).sub_const 1

def cutoff (r : ℝ) (f : Field d) : Field d where
  u x := χ (rampArg r f x)
  grad x := deriv χ (rampArg r f x) • (r • f.grad x)
  Hess x := deriv χ (rampArg r f x) • (r • f.Hess x) +
    (deriv (deriv χ) (rampArg r f x) • (r • innerSL ℝ (f.grad x))).smulRight (r • f.grad x)
  first x := by
    rw [map_smul,map_smul]
    exact ((cutoff_smooth.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt x
      (ramp_deriv r f x)
  second x := (((cutoff_first.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt x
    (ramp_deriv r f x)).smul ((f.second x).const_smul r)
  smooth := by
    have hc := cutoff_first.continuous.comp (ramp_cont r f)
    have hc' := cutoff_first.continuous_deriv_one.comp (ramp_cont r f)
    have h₀ : Continuous (fun x => r • innerSL ℝ (f.grad x)) :=
      (continuous_const (y := r)).smul ((innerSL ℝ).continuous.comp f.cgrad)
    exact (hc.smul ((continuous_const (y := r)).smul f.smooth)).add
      (((StrongDual.smulRightL ℝ (Plane d) (Plane d)).continuous.comp
        (hc'.smul h₀)).clm_apply ((continuous_const (y := r)).smul f.cgrad))

#print axioms cutoff_coefficient
#print axioms cutoff

end NonLocalLib.Application.I6.Graded.Fifth

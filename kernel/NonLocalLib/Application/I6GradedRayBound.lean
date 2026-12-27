module

public import NonLocalLib.Application.I6GradedChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the midpoint error on a convex element
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

namespace Region
variable (R : Region d)


theorem half_integral {z : Plane d} (hz : z ∈ R.cell) {g : Plane d → ℝ}
    (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    (∫ x in R.cell, ∫ t in Icc (0:ℝ) 1, g (chord x z t)) ≤
      (2:ℝ)^d * ∫ x in R.cell, g x := by
  let q (x : Plane d) (t : ℝ) := g (chord x z t)
  have hc : Continuous (Function.uncurry q) := by unfold q Function.uncurry chord; fun_prop
  have hi : Integrable (Function.uncurry q)
      ((volume.restrict R.cell).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (R.compact.prod isCompact_Icc)
  rw [integral_integral_swap (f:=q) hi]
  apply le_trans (integral_mono_ae hi.integral_prod_right
    (integrableOn_const (C:=(2:ℝ)^d * ∫ x in R.cell, g x) (by finiteness)) _)
  · rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  exact R.chord_bound hz hg hp ht

def gap (f : Plane d → Z) (x z : Plane d) := ‖f x - f (chord x z 1)‖^2

omit [CompleteSpace Z] [InnerProductSpace ℝ Z] in
theorem gap_cont {f : Plane d → Z} (hf : Continuous f) :
    Continuous (Function.uncurry (gap f)) := by
  unfold gap Function.uncurry chord
  fun_prop

omit [CompleteSpace Z] in
theorem half_dist {z : Plane d} (hz : z ∈ R.cell)
    {f : Plane d → Z} {g : Plane d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 ≤ g x) (hd : R.Along h f g) :
    (∫ x in R.cell, gap f x z) ≤ h^2 * ((2:ℝ)^d * ∫ x in R.cell, g x) := by
  let q (x : Plane d) (t : ℝ) := g (chord x z t)
  have hc : Continuous (Function.uncurry q) := by unfold q Function.uncurry chord; fun_prop
  have hi : Integrable (Function.uncurry q)
      ((volume.restrict R.cell).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (R.compact.prod isCompact_Icc)
  have ht : Continuous (fun x => gap f x z) :=
    (gap_cont hf).comp (continuous_id.prodMk continuous_const)
  apply le_trans _ (mul_le_mul_of_nonneg_left (R.half_integral hz hg hp) (sq_nonneg h))
  rw [← integral_const_mul]
  apply integral_mono_ae (ht.continuousOn.integrableOn_compact R.compact)
    (hi.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) R.compact.measurableSet] with x hx
  have p := curve_bound (f:=fun t => f (chord x z t)) (g:=fun t => h^2 * g (chord x z t))
    (by unfold chord; fun_prop) (by unfold chord; fun_prop) (hd x hx z hz)
  rw [chord_zero,integral_const_mul] at p
  exact p

end Region

end Reference

end NonLocalLib.Application.I6.Graded

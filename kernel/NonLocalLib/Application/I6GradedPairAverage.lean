module

public import NonLocalLib.Application.I6GradedRayBound
public import NonLocalLib.Application.I6GradedAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two halves of a chord give a variance estimate in every dimension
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


omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
theorem product {q : Plane d → Plane d → Z} (hq : Continuous (Function.uncurry q)) :
    Integrable (Function.uncurry q) ((volume.restrict R.cell).prod (volume.restrict R.cell)) := by
  rw [Measure.prod_restrict]
  exact hq.continuousOn.integrableOn_compact (R.compact.prod R.compact)

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
theorem pair_mid (f : Plane d → Z) (x z : Plane d) :
    ‖f x - f z‖^2 ≤ 2*(gap f x z + gap f z x) := by
  unfold gap
  rw [chord_mid z x]
  have h := norm_sub_le_norm_sub_add_norm_sub (f x) (f (chord x z 1)) (f z)
  rw [norm_sub_rev (f (chord x z 1)) (f z)] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖f x - f (chord x z 1)‖ - ‖f z - f (chord x z 1)‖)]

omit [CompleteSpace Z] in
theorem pair_bound {f : Plane d → Z} {g : Plane d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) (hd : R.Along h f g) :
    (∫ x in R.cell, ∫ z in R.cell, ‖f x-f z‖^2) ≤
      4 * volume.real R.cell * (h^2 * ((2:ℝ)^d * ∫ x in R.cell, g x)) := by
  let P := (volume.restrict R.cell).prod (volume.restrict R.cell)
  let q := fun x z => ‖f x-f z‖^2
  let a := fun x z => gap f x z
  let b := fun x z => gap f z x
  have hi := R.product (gap_cont hf)
  have hj := R.product (q:=b) (show Continuous ((Function.uncurry (gap f)) ∘ Prod.swap) from
    (gap_cont hf).comp continuous_swap)
  have hq := R.product (q:=q) (by unfold q Function.uncurry; fun_prop)
  have he : (∫ w, Function.uncurry a w ∂P) = ∫ z in R.cell, ∫ x in R.cell, gap f x z :=
    integral_prod_symm _ hi
  have he' : (∫ w, Function.uncurry b w ∂P) = ∫ z in R.cell, ∫ x in R.cell, gap f x z :=
    integral_prod _ hj
  have le := integral_mono hq ((hi.add hj).const_mul 2) (fun p => pair_mid f p.1 p.2)
  change (∫ w, Function.uncurry q w ∂P) ≤ ∫ w, 2*(Function.uncurry a w + Function.uncurry b w) ∂P at le
  rw [integral_const_mul,integral_add hi hj,he,he',integral_prod _ hq] at le
  have hc := integral_mono_ae hi.integral_prod_right
    (integrableOn_const (C:=h^2 * ((2:ℝ)^d * ∫ x in R.cell, g x)) R.compact.measure_ne_top)
    ((ae_restrict_mem R.compact.measurableSet).mono (fun _ hz => R.half_dist hz hf hg hp hd))
  rw [setIntegral_const,smul_eq_mul] at hc
  simp only [Function.uncurry_apply_pair] at hc
  apply le.trans
  linarith only [hc]

end Region

end Reference

end NonLocalLib.Application.I6.Graded

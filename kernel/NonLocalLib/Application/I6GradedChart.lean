module

public import NonLocalLib.Application.I6GradedPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First and second derivatives pulled back by the element map

In reference coordinates, convexity is available even when the element is represented by a non-affine map. The speed bound is a first-derivative bound on the chart in reference units.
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


structure Chart (d : ℕ) (h : ℝ) where
  R : Region d
  loc : Plane d → Plane d
  cont : Continuous loc
  speed : ∀ x ∈ R.cell, ∀ z ∈ R.cell, ∀ t ∈ Ioo (0:ℝ) 1,
    ∃ v, HasDerivAt (fun r => loc (chord x z r)) v t ∧ ‖v‖ ≤ h

structure Field (d : ℕ) where
  u : Plane d → ℝ
  grad : Plane d → Plane d
  Hess : Plane d → Plane d →L[ℝ] Plane d
  first : ∀ x, HasFDerivAt u (innerSL ℝ (grad x)) x
  second : ∀ x, HasFDerivAt grad (Hess x) x
  smooth : Continuous Hess

theorem Field.cont (f : Field d) : Continuous f.u :=
  continuous_iff_continuousAt.mpr fun x => (f.first x).continuousAt

theorem Field.cgrad (f : Field d) : Continuous f.grad :=
  continuous_iff_continuousAt.mpr fun x => (f.second x).continuousAt

namespace Chart
variable (K : Chart d h) (f : Field d)

def u (x : Plane d) := f.u (K.loc x)
def grad (x : Plane d) := f.grad (K.loc x)
def curvature (x : Plane d) := ‖f.Hess (K.loc x)‖^2

theorem cont_u : Continuous (K.u f) := f.cont.comp K.cont

theorem cont_g : Continuous (K.grad f) := f.cgrad.comp K.cont

theorem cont_curv : Continuous (K.curvature f) := (f.smooth.comp K.cont).norm.pow 2

theorem curv_nn (x) : 0 ≤ K.curvature f x := sq_nonneg _

theorem along_grad : K.R.Along h (K.grad f) (K.curvature f) := by
  intro x hx z hz t ht
  obtain ⟨v,hv,hvle⟩ := K.speed x hx z hz t ht
  let A := f.Hess (K.loc (chord x z t))
  refine ⟨A v,(f.second _).comp_hasDerivAt t hv,?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_left hvle (norm_nonneg A))) 2).trans_eq
      (by change (‖A‖ * h)^2 = h^2 * ‖A‖^2; ring)

theorem along_remainder (b : Plane d) :
    K.R.Along h (fun x => K.u f x - ⟪b,K.loc x⟫)
      (fun x => ‖K.grad f x - b‖^2) := by
  intro x hx z hz t ht
  obtain ⟨v,hv,hvle⟩ := K.speed x hx z hz t ht
  have hd := ((f.first _).comp_hasDerivAt t hv).sub ((hasDerivAt_const t b).inner ℝ hv)
  simp only [inner_zero_left,add_zero,innerSL_apply_apply,← inner_sub_left] at hd
  let w := K.grad f (chord x z t) - b
  refine ⟨⟪w,v⟫,hd,?_⟩
  have h' := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w v).trans
    (mul_le_mul_of_nonneg_left hvle (norm_nonneg _))) 2
  rw [Real.norm_eq_abs,sq_abs]
  rw [sq_abs] at h'
  exact h'.trans_eq (by change (‖w‖*h)^2 = h^2*‖w‖^2; ring)

end Chart

end Reference

end NonLocalLib.Application.I6.Graded

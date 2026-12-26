module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# H9 · Integration on the pieces of the deformed contour

Jin, Li and Zhou (2017), Appendix B, p. 18. Convex patches on
each side of the positive real axis suffice, including the boundary.
The contour need not be the graph of a function of the imaginary part.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open MeasureTheory Complex Set Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem integral_endpoints {a b : ℝ} {F f : ℝ → E}
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt F (f t) (uIcc a b) t)
    (hc : ContinuousOn f (uIcc a b)) :
    (∫ t in a..b, f t) = F b-F a := by
  have hi := hc.intervalIntegrable (μ := volume)
  rcases le_total a b with hab|hba
  · rw [uIcc_of_le hab] at hd
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi
  · rw [uIcc_of_ge hba] at hd
    rw [intervalIntegral.integral_symm,neg_eq_iff_eq_neg,neg_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi.symm

theorem along {a b : ℝ} {γ v : ℝ → ℂ} {D : Set ℂ} {F f : ℂ → E}
    (hp : ∀ z ∈ D, HasDerivWithinAt F (f z) D z)
    (hc : ContinuousOn f D)
    (hm : MapsTo γ (uIcc a b) D)
    (hg : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v) :
    (∫ t in a..b, v t • f (γ t)) = F (γ b)-F (γ a) := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  refine integral_endpoints (F := F ∘ γ) ?_ ?_
  · intro t ht
    exact (hp _ (hm ht)).scomp t (hg t).hasDerivWithinAt hm
  · exact hv.continuousOn.smul (hc.comp hγ.continuousOn hm)

theorem real_path_deriv (t : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 t :=
  (hasDerivAt_id' (t:ℂ)).comp_ofReal

def direction (φ : ℝ) : ℂ := exp (φ * I)

def point (r φ : ℝ) : ℂ := r * direction φ

def line (a y : ℝ) : ℂ := a + y * I

theorem point_coordinates (r θ : ℝ) :
    point r θ = line (r * Real.cos θ) (r * Real.sin θ) := by
  simp [point,direction,line,Complex.exp_mul_I]
  ring

theorem point_zero (r : ℝ) : point r 0 = (r:ℂ) := by simp [point,direction]

theorem ray_deriv (θ r : ℝ) : HasDerivAt (fun x => point x θ) (direction θ) r := by
  simpa only [one_mul] using! (real_path_deriv r).mul_const (direction θ)

theorem arc_deriv (r θ : ℝ) : HasDerivAt (point r) (point r θ * I) θ := by
  simpa only [point,direction,one_mul,mul_assoc] using!
    ((real_path_deriv θ).mul_const I).cexp.const_mul (r:ℂ)

theorem line_deriv (a y : ℝ) : HasDerivAt (line a) I y := by
  simpa only [line,one_mul] using! ((real_path_deriv y).mul_const I).const_add (a:ℂ)

theorem cross_deriv (x b : ℝ) : HasDerivAt (fun t => line t b) 1 x :=
  (real_path_deriv x).add_const ((b:ℂ)*I)

theorem arc_cont (r : ℝ) : Continuous (point r) :=
  continuous_iff_continuousAt.mpr fun t => (arc_deriv r t).continuousAt

end NonLocalLib.Application.H9Continue

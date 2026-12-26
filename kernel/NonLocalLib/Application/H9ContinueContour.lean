module

public import NonLocalLib.Application.H9ContinueIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Deform the vertical line into both rays and the circular arc

Taking the line through the arc midpoint avoids an extra real
connector. The upper and lower horizontal pieces cancel by
periodicity, proved separately for each integrand below.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open MeasureTheory Complex Set Finset
open scoped Real


/-- The two choices θ and −θ give convex patches on the two
sides of the positive real axis. The origin is excluded for the
geometry of the truncated sector. -/
def patch (δ R θ : ℝ) : Set ℂ := convexHull ℝ
  ((point δ '' uIcc 0 θ ∪ (fun r => point r θ) '' uIcc δ R) ∪
    (line δ '' uIcc 0 (R * Real.sin θ) ∪
      (fun x => line x (R * Real.sin θ)) '' uIcc δ (R * Real.cos θ)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

def vertical (δ y : ℝ) (f : ℂ → E) : E :=
  ∫ s in (0:ℝ)..y, I • f (line δ s)

def crossbar (δ x b : ℝ) (f : ℂ → E) : E :=
  ∫ s in δ..x, f (line s b)

def branch (δ R θ : ℝ) (f : ℂ → E) : E :=
  (∫ φ in (0:ℝ)..θ, (point δ φ * I) • f (point δ φ)) +
    ∫ r in δ..R, direction θ • f (point r θ)

/-- The orientation is from the lower ray to the upper ray. -/
def contour (δ R θ : ℝ) (f : ℂ → E) := branch δ R θ f - branch δ R (-θ) f

variable [IsScalarTower ℝ ℂ E] [CompleteSpace E] {f : ℂ → E} {δ R θ τ : ℝ}

theorem branch_vertical (hf : DifferentiableOn ℂ f (patch δ R θ)) :
    branch δ R θ f = vertical δ (R * Real.sin θ) f +
      crossbar δ (R * Real.cos θ) (R * Real.sin θ) f := by
  obtain ⟨F,hF⟩ := (convex_convexHull ℝ _).exists_forall_hasDerivWithinAt hf
  have ha : MapsTo (point δ) (uIcc 0 θ) (patch δ R θ) :=
    fun _ h => subset_convexHull ℝ _ (.inl (.inl (mem_image_of_mem _ h)))
  have hr : MapsTo (fun r => point r θ) (uIcc δ R) (patch δ R θ) :=
    fun _ h => subset_convexHull ℝ _ (.inl (.inr (mem_image_of_mem _ h)))
  have hv : MapsTo (line δ) (uIcc 0 (R * Real.sin θ)) (patch δ R θ) :=
    fun _ h => subset_convexHull ℝ _ (.inr (.inl (mem_image_of_mem _ h)))
  have hx : MapsTo (fun x => line x (R * Real.sin θ))
      (uIcc δ (R * Real.cos θ)) (patch δ R θ) :=
    fun _ h => subset_convexHull ℝ _ (.inr (.inr (mem_image_of_mem _ h)))
  have ea := along hF hf.continuousOn ha (arc_deriv δ) ((arc_cont δ).mul continuous_const)
  have er := along hF hf.continuousOn hr (v := fun _ => direction θ)
    (ray_deriv θ) continuous_const
  have ev := along hF hf.continuousOn hv (v := fun _ => I) (line_deriv δ) continuous_const
  have ex := along hF hf.continuousOn hx (v := fun _ => 1)
    (fun x => cross_deriv x _) continuous_const
  simp only [one_smul] at ex
  rw [branch,vertical,crossbar,ea,er,ev,ex,point_zero,point_coordinates R θ]
  rw [show line δ 0 = (δ:ℂ) by simp [line]]
  abel

theorem deform (hu : DifferentiableOn ℂ f (patch δ R θ))
    (hl : DifferentiableOn ℂ f (patch δ R (-θ)))
    (hp : ∀ x, f (line x (R * Real.sin θ)) = f (line x (-(R * Real.sin θ)))) :
    contour δ R θ f = vertical δ (R * Real.sin θ) f -
      vertical δ (-(R * Real.sin θ)) f := by
  rw [contour,branch_vertical hu,branch_vertical hl,Real.sin_neg,Real.cos_neg,mul_neg]
  have he : crossbar δ (R * Real.cos θ) (R * Real.sin θ) f =
      crossbar δ (R * Real.cos θ) (-(R * Real.sin θ)) f := by
    apply intervalIntegral.integral_congr
    exact fun x _ => hp x
  rw [he]
  abel

#print axioms deform

end NonLocalLib.Application.H9Continue

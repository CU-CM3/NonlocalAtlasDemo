module

public import NonLocalLib.Application.H9ContinueSector
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
# H9 · Linear combinations of contour integrals

The contour includes the step-size prefactor τ/(2πi). A term in
the paper with prefactor 1/(2πi) therefore has one fewer power of
τ inside inverseContour.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open MeasureTheory Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {δ R θ τ : ℝ} {n : ℕ} {F G : ℂ → E}

theorem integrand_holomorphic (hF : DifferentiableOn ℂ F (sheet τ δ R θ))
    (n : ℕ) {D : Set ℂ} (hD : D ⊆ patch δ R θ ∪ patch δ R (-θ)) :
    DifferentiableOn ℂ (integrand τ n F) D := by
  have hd : DifferentiableOn ℂ (diskPoint τ) D :=
    fun z _ => (disk_deriv τ z).differentiableAt.differentiableWithinAt
  have hw : DifferentiableOn ℂ (weight τ n) D :=
    ((differentiableOn_const _).mul differentiableOn_id).cexp
  exact hw.smul (hF.comp hd (fun z hz => .inr ⟨z,hD hz,rfl⟩))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem Sector.coefficient (g : Sector τ δ R θ) {v : ℕ → E}
    (h : Expansion n F v) (hF : DifferentiableOn ℂ F (sheet τ δ R θ)) :
    v n = inverseContour τ δ R θ n F :=
  h.invert g.step g.radius g.cutoff
    (integrand_holomorphic hF _ Set.subset_union_left)
    (integrand_holomorphic hF _ Set.subset_union_right)

theorem Sector.vertical_formula (g : Sector τ δ R θ)
    (hF : DifferentiableOn ℂ F (sheet τ δ R θ)) (n : ℕ) :
    contour δ R θ (integrand τ n F) =
      vertical δ (R * Real.sin θ) (integrand τ n F) -
      vertical δ (-(R * Real.sin θ)) (integrand τ n F) := by
  refine deform (integrand_holomorphic hF _ Set.subset_union_left)
    (integrand_holomorphic hF _ Set.subset_union_right) ?_
  intro x
  rw [integrand,integrand,periodic_disk g.cutoff,periodic_weight g.cutoff]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem vertical_integrable (hδ : 0 < δ) (hτ : 0 < τ)
    (hF : DifferentiableOn ℂ F disc) (n : ℕ) (b : ℝ) :
    IntervalIntegrable (fun y => I • integrand τ n F (line δ y)) volume 0 b := by
  apply Continuous.intervalIntegrable
  apply Continuous.const_smul
  have hl : Continuous (line δ) :=
    continuous_iff_continuousAt.mpr fun y => (line_deriv δ y).continuousAt
  have hd : Continuous (diskPoint τ) :=
    continuous_iff_continuousAt.mpr fun z => (disk_deriv τ z).continuousAt
  have hw : Continuous (weight τ n) := by unfold weight; fun_prop
  exact (hw.comp hl).smul (hF.continuousOn.comp_continuous (hd.comp hl)
    (fun y => disk_inside hτ (by simpa [line] using hδ)))

theorem Sector.add (g : Sector τ δ R θ)
    (hF : DifferentiableOn ℂ F (sheet τ δ R θ))
    (hG : DifferentiableOn ℂ G (sheet τ δ R θ)) (n : ℕ) :
    inverseContour τ δ R θ n (fun z => F z+G z) =
      inverseContour τ δ R θ n F + inverseContour τ δ R θ n G := by
  have hv (b : ℝ) : vertical δ b (integrand τ n (fun z => F z+G z)) =
      vertical δ b (integrand τ n F) + vertical δ b (integrand τ n G) := by
    unfold vertical
    have hf := vertical_integrable g.radius g.step (hF.mono Set.subset_union_left) n b
    have hg := vertical_integrable g.radius g.step (hG.mono Set.subset_union_left) n b
    rw [← intervalIntegral.integral_add hf hg]
    exact intervalIntegral.integral_congr (fun _ _ => by simp only [integrand,smul_add])
  rw [inverseContour,inverseContour,inverseContour,g.vertical_formula (hF.fun_add hG),
    g.vertical_formula hF,g.vertical_formula hG,hv,hv]
  simp only [smul_sub,smul_add]
  abel

#print axioms Sector.coefficient

end NonLocalLib.Application.H9Continue

module

public import NonLocalLib.Kernel.FractionalLaplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise cancellation and continuity of the fractional Laplacian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
namespace NonLocalLib.Kernel.Fractional

open Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform estimate from the first derivative of the gradient. -/
theorem second_pointwise (f : SchwartzMap E ℂ) (z x : E) :
    ‖second f z x‖ ≤ SchwartzMap.seminorm ℝ 0 1 (SchwartzMap.fderivCLM ℝ E ℂ f) * ‖z‖ ^ 2 := by
  let g := SchwartzMap.fderivCLM ℝ E ℂ f
  have hd (y : E) : HasFDerivAt (diff f z) (diff g z y) y := by
    have ha : HasFDerivAt (fun t => f (t + z)) (g (y + z)) y := by
      simpa [Function.comp_def, g] using
        (f.hasFDerivAt (y + z)).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const z)
    exact ha.sub (f.hasFDerivAt y)
  have hb (y : E) : ‖diff g z y‖ ≤ SchwartzMap.seminorm ℝ 0 1 g * ‖z‖ := by
    simpa [diff] using SchwartzMap.norm_sub_le_seminorm_mul_norm ℝ g (x := y) (y := y+z)
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := diff g z) (fun y _ => (hd y).hasFDerivWithinAt)
    (fun y _ => hb y) (convex_univ : Convex ℝ (univ : Set E)) (mem_univ x) (mem_univ (x + -z))
  simpa [second, diff, sq, mul_assoc, g] using h

theorem second_uniform (f : SchwartzMap E ℂ) (z x : E) :
    ‖second f z x‖ ≤ 4 * SchwartzMap.seminorm ℝ 0 0 f := by
  have hb (y : E) : ‖diff f z y‖ ≤ 2 * SchwartzMap.seminorm ℝ 0 0 f := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (SchwartzMap.norm_le_seminorm ℝ f (y+z))
      (SchwartzMap.norm_le_seminorm ℝ f y))
  exact (norm_sub_le (diff f z (x + -z)) (diff f z x)).trans
    ((add_le_add (hb _) (hb _)).trans_eq (by ring))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : ℝ}

/-- A single integrable bound for every base point, including the singularity. -/
theorem centered_dominated (hs : 0 < s) (hs' : s < 1) (f : SchwartzMap E ℂ) :
    ∃ b : E → ℝ, Integrable b ∧ ∀ x z, ‖centered s f z x‖ ≤ b z := by
  let L := SchwartzMap.seminorm ℝ 0 1 (SchwartzMap.fderivCLM ℝ E ℂ f)
  let B := 4 * SchwartzMap.seminorm ℝ 0 0 f
  have hL : 0 ≤ L := apply_nonneg _ _
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (apply_nonneg _ _)
  let g := fun z : E => min (L * ‖z‖ ^ 2) B
  have hg (z : E) : 0 ≤ g z := le_min (mul_nonneg hL (sq_nonneg _)) hB
  refine ⟨fun z => weight (2*s) z * g z, ?_, ?_⟩
  · apply quadratic_integrable hs hs' hL hB (by unfold g; fun_prop)
    · intro z _
      rw [Real.norm_of_nonneg (hg z)]
      exact min_le_left _ _
    · intro z _
      rw [Real.norm_of_nonneg (hg z)]
      exact min_le_right _ _
  · intro x z
    rw [centered, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (le_min (second_pointwise f z x) (second_uniform f z x))
      (weight_nonneg _ _)

omit [Nontrivial E] in
theorem centered_measurable (s : ℝ) (f : SchwartzMap E ℂ) (x : E) :
    Measurable (fun z => centered s f z x) := by
  have hw := weight_measurable (E := E) (2*s)
  have hf := f.continuous
  unfold centered second diff
  fun_prop

/-- All centered integrals converge, not only those at almost every base point. -/
theorem centered_at (hs : 0 < s) (hs' : s < 1) (f : SchwartzMap E ℂ) (x : E) :
    Integrable (fun z => centered s f z x) := by
  obtain ⟨b, hi, hb⟩ := centered_dominated hs hs' f
  exact hi.mono' (centered_measurable s f x).aestronglyMeasurable (ae_of_all _ (hb x))

theorem laplace_continuous (hs : 0 < s) (hs' : s < 1) (e : E) (f : SchwartzMap E ℂ) :
    Continuous (laplace s e f) := by
  obtain ⟨b, hi, hb⟩ := centered_dominated hs hs' f
  apply continuous_const.mul
  apply continuous_of_dominated (fun x => (centered_measurable s f x).aestronglyMeasurable)
    (fun x => ae_of_all _ (hb x)) hi
  filter_upwards with z
  have hf := f.continuous
  unfold centered second diff
  fun_prop

end NonLocalLib.Kernel.Fractional

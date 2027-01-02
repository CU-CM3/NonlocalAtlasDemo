module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strong L² derivatives from pointwise velocities

The exceptional set in the derivative and the local envelope is fixed.
The representatives themselves may change on time-dependent null sets.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.DominatedSlope

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] {μ : Measure X} {s : Set ℝ} {t r : ℝ}

theorem bound {f g : ℝ → E} {C : ℝ} (hs : Convex ℝ s)
    (ht : t ∈ s) (hr : r ∈ s) (hd : ∀ a ∈ s, HasDerivAt f (g a) a)
    (hb : ∀ a ∈ s, ‖g a‖ ≤ C) : ‖slope f t r‖ ≤ C := by
  have h0 := (norm_nonneg _).trans (hb t ht)
  by_cases h : r = t
  · simpa [h,slope_def_module] using h0
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hd a ha).hasDerivWithinAt) hb ht hr
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  rwa [mul_comm]

theorem sq_distance (U V : Lp E 2 μ) {u v : X → E}
    (hu : ⇑U =ᵐ[μ] u) (hv : ⇑V =ᵐ[μ] v) :
    ‖U - V‖ ^ 2 = ∫ x, ‖u x - v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub U V,hu,hv] with x hx h₁ h₂
  rw [hx,Pi.sub_apply,h₁,h₂,real_inner_self_eq_norm_sq]

theorem represented {U : ℝ → Lp E 2 μ} {u : ℝ → X → E}
    (hu : ⇑(U t) =ᵐ[μ] u t) (hr : ⇑(U r) =ᵐ[μ] u r) :
    ⇑(slope U t r) =ᵐ[μ] fun x => slope (fun a => u a x) t r := by
  filter_upwards [Lp.coeFn_smul (r-t)⁻¹ (U r - U t),Lp.coeFn_sub (U r) (U t),hu,hr]
    with x hx h h₁ h₂
  rw [slope_def_module,hx,Pi.smul_apply,h,Pi.sub_apply,h₁,h₂,slope_def_module]

theorem strong {U : ℝ → Lp E 2 μ} {V : Lp E 2 μ} {u v : ℝ → X → E} {G : X → ℝ}
    (hs : Convex ℝ s) (ht : s ∈ 𝓝 t)
    (hu : ∀ a ∈ s, ⇑(U a) =ᵐ[μ] u a) (hv : ⇑V =ᵐ[μ] v t)
    (hg : MemLp G 2 μ)
    (hd : ∀ᵐ x ∂μ, ∀ a ∈ s, HasDerivAt (fun b => u b x) (v a x) a ∧ ‖v a x‖ ≤ G x) :
    HasDerivAt U V t := by
  let f := fun a x => slope (fun b => u b x) t a
  have ht' := mem_of_mem_nhds ht
  have he := fun a ha => represented (hu t ht') (hu a ha)
  have hr : ∀ᶠ a in 𝓝[≠] t, a ∈ s := mem_nhdsWithin_of_mem_nhds ht
  have hdct : Tendsto (fun a => ∫ x, ‖f a x - v t x‖ ^ 2 ∂μ) (𝓝[≠] t)
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * G x ^ 2)
      ?_ ?_ (hg.integrable_sq.const_mul _) ?_
    · filter_upwards [hr] with a ha
      have hm : AEStronglyMeasurable (f a) μ :=
        (Lp.aestronglyMeasurable _).congr (he a ha)
      exact ((hm.sub ((Lp.aestronglyMeasurable V).congr hv)).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    · filter_upwards [hr] with a ha
      filter_upwards [hd] with x hx
      have hb : ‖f a x‖ ≤ G x := bound (g := fun r => v r x) hs ht' ha
        (fun b hb => (hx b hb).1) (fun b hb => (hx b hb).2)
      have h := (norm_sub_le (f a x) (v t x)).trans (add_le_add hb (hx t ht').2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (f a x - v t x)]
    · filter_upwards [hd] with x hx
      have h := hasDerivAt_iff_tendsto_slope.mp (hx t ht').1
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  have hn : Tendsto (fun a => ‖slope U t a - V‖ ^ 2) (𝓝[≠] t) (𝓝 0) := by
    rw [integral_zero] at hdct
    exact hdct.congr' (hr.mono fun _ ha => (sq_distance _ _ (he _ ha) hv).symm)
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using hn.sqrt

end NonLocalLib.Kernel.DominatedSlope

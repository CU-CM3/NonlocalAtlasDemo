module

public import NonLocalLib.Application.E1OscKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Extending compactly supported tests by zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cross_row (hg : 0 < g) (hz : ∀ y ∉ B, v y = 0)
    (hi : ∀ x, v x ≠ 0 → closedBall x g ⊆ B)
    (hy : y ∉ B) (x : E) (p a : ℝ) :
    density p a v (x,y) = row (scaled p a g) (pth p v) (x,y) := by
  change radial a (x-y) * |v x-v y|^p = scaled p a g (x-y) * |v x|^p
  rw [hz y hy, sub_zero]
  by_cases hx : v x = 0
  · rw [hx,abs_zero]
    by_cases hp : p = 0
    · simp only [hp,scaled,Real.rpow_zero,mul_one]
    rw [zero_rpow hp,mul_zero,mul_zero]
  have hd : g < ‖x-y‖ := by
    by_contra! h
    exact hy (hi x hx (by simpa only [mem_closedBall,dist_comm y x,dist_eq_norm] using h))
  rw [shell_eq hg hd.le,shell]

theorem glue (hv : Space (μ.restrict B) p a v) (hb : MeasurableSet B)
    (hg : 0 < g) (hz : ∀ y ∉ B, v y = 0) (hp : 0 < p)
    (hi : ∀ x, v x ≠ 0 → closedBall x g ⊆ B)
    (hint : Integrable (scaled p a g) μ) : Space μ p a v := by
  have hm := hv.measurable
  have h₀ : Integrable (pth p v) μ := by
    apply ((integrable_indicator_iff hb).mpr (show IntegrableOn (pth p v) B μ from hv.finite)).congr
    filter_upwards with x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,pth,hz x hx,abs_zero,zero_rpow hp.ne']
  refine ⟨hm,h₀,?_⟩
  have hn (z : E × E) : 0 ≤ density p a v z :=
    mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)
  have h₁ := hv.seminorm
  rw [Measure.prod_restrict] at h₁
  have h₂ := (integrable_indicator_iff (hb.prod hb)).mpr h₁
  let J := scaled p a g (E := E)
  have hj : Measurable J := by unfold J scaled radial; fun_prop
  have h₃ := (local_pair (B := univ) hj hint (scaled_nonneg _ _ hg)
    (pth_meas hm p) h₀.restrict (pth_nn _ _)).1
  rw [Measure.restrict_univ] at h₃
  have h₄ (z : E × E) : 0 ≤ row J (pth p v) z :=
    mul_nonneg (scaled_nonneg _ _ hg _) (pth_nn _ _ _)
  refine (h₂.add h₃).mono_nonneg (show Measurable (density p a v) by
    unfold density radial; fun_prop).aestronglyMeasurable (Eventually.of_forall hn) ?_
  filter_upwards with z
  rw [Pi.add_apply,bothRows,Pi.add_apply,Function.comp_apply]
  by_cases hz' : z ∈ B ×ˢ B
  · rw [indicator_of_mem hz']
    exact le_add_of_nonneg_right (add_nonneg (h₄ _) (h₄ _))
  rw [indicator_of_notMem hz',zero_add]
  by_cases hy : z.2 ∈ B
  · have hx : z.1 ∉ B := fun hx => hz' ⟨hx,hy⟩
    have he : density p a v z = density p a v z.swap := by simp [density,radial,norm_sub_rev z.2 z.1,abs_sub_comm (v z.2)]
    exact he.trans_le ((cross_row hg hz hi hx z.2 p a).trans_le (le_add_of_nonneg_left (h₄ _)))
  exact (cross_row hg hz hi hy z.1 p a).trans_le (le_add_of_nonneg_right (h₄ _))

end NonLocalLib.Application.E1.Osc

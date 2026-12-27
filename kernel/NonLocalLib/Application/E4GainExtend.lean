module

public import NonLocalLib.Application.E4GainProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Finite global energy of cutoff tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
theorem extend_product (hp : 0 < p) (hc : Cut B φ M) (hm : MeasurableSet B)
    (hu : Space (μ.restrict B) p a u) (hg : Integrable (gain p a) μ) :
    Space μ p a (fun x => u x*φ x) := by
  have hm₀ := hu.measurable
  have hm₁ := hc.meas
  have hM := hc.constant
  have hv : Measurable (restricted B p u) :=
    ((continuous_abs.measurable.comp hm₀).pow_const _).indicator hm
  have hi : Integrable (restricted B p u) μ := (integrable_indicator_iff hm).mpr hu.finite
  have hd : Integrable (localDensity B p a u) (μ.prod μ) := by
    rw [localDensity,integrable_indicator_iff (hm.prod hm),IntegrableOn,← Measure.prod_restrict]
    exact hu.seminorm
  refine ⟨hm₀.mul hm₁,?_,?_⟩
  · refine (hi.mul_const (M^p)).mono_nonneg (by apply Measurable.aestronglyMeasurable;fun_prop)
      (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards with x
    by_cases hx : x ∈ B
    · rw [restricted,indicator_of_mem hx,abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (by
        rw [abs_of_nonneg (hc.pos x)];exact hc.bound x) hp.le) (by positivity)
    rw [hc.support x hx,mul_zero,abs_zero,zero_rpow hp.ne']
    exact mul_nonneg (restricted_nn _ _ _ _) (by positivity)
  let J := fun z : E × E => 2^p*M^p*(localDensity B p a u z +
    gain p a (z.1-z.2)*(restricted B p u z.1+restricted B p u z.2))
  have hj : Integrable J (μ.prod μ) := (hd.add (pair_int hv hi hg)).const_mul _
  have hn (x y : E) : 0 ≤ J (x,y) :=
    mul_nonneg (by positivity) (add_nonneg (local_nn _ _ _ _ _)
      (mul_nonneg (gain_pos _ _ _) (add_nonneg (restricted_nn _ _ _ _) (restricted_nn _ _ _ _))))
  have hx (x y : E) (h : x ∈ B) : density p a (fun x => u x*φ x) (x,y) ≤ J (x,y) :=
    (point_active hp hc u h y a).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (restricted_nn _ _ _ _))
        (gain_pos _ _ _))) (by positivity))
  refine (hj.add hj.swap).mono_nonneg (by
    unfold density radial;apply Measurable.aestronglyMeasurable; fun_prop)
    (Eventually.of_forall fun _ => mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)) ?_
  refine Eventually.of_forall ?_
  rintro ⟨x,y⟩
  change density _ _ _ (x,y) ≤ J (x,y) + J (y,x)
  by_cases h : x ∈ B
  · exact le_add_of_le_of_nonneg (hx x y h) (hn _ _)
  by_cases h' : y ∈ B
  · apply le_add_of_nonneg_of_le (hn _ _)
    have hh := hx y x h'
    simp only [density,radial] at hh ⊢
    rwa [abs_sub_comm,norm_sub_rev]
  simp only [density,hc.support x h,hc.support y h',mul_zero,sub_zero,abs_zero,
    zero_rpow hp.ne']
  exact add_nonneg (hn _ _) (hn _ _)

end NonLocalLib.Application.E4.Gain

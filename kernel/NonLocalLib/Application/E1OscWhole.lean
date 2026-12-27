module

public import NonLocalLib.Application.E1OscLocal
public import NonLocalLib.Application.E1Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Fractional Sobolev data give every exterior moment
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

variable [Nontrivial E]

variable {θ α : ℝ}

omit [BorelSpace E] [Nontrivial E] in
theorem localize (hu : Space μ p a u) (S : Set E) :
    Space (μ.restrict S) p a u := by
  refine ⟨hu.measurable,hu.finite.restrict,?_⟩
  rw [Measure.prod_restrict]
  exact hu.seminorm.restrict

omit [Nontrivial E] in
theorem whole_tail (hu : Space μ p a u) (hp : 1 < p) (ha : 0 ≤ a)
    (hg : Integrable (gain p a) μ) : Remote μ p a u := by
  intro o r hr
  have h₁ := E1InteriorEnergy.far_int hp ha (by positivity : 0 < 2*r) hu hg o
  have h₂ := E1InteriorEnergy.far_int hp ha (by positivity : 0 < 2*r) (space_neg hu) hg o
  rw [show 2*r/2 = r by ring] at h₁ h₂
  have hm := hu.measurable
  refine (h₁.add h₂).mono_nonneg (show Measurable (far p a u o) by
    unfold far radial;fun_prop).aestronglyMeasurable (Eventually.of_forall (far_nn _ _ _ _)) ?_
  filter_upwards with y
  change far p a u o y ≤ E1InteriorEnergy.far p a u o y +
    E1InteriorEnergy.far p a (fun x => -u x) o y
  rcases le_total 0 (u y) with h|h
  · refine le_add_of_le_of_nonneg ?_ (E1InteriorEnergy.far_nn _ _ _ _ _)
    simp only [far,E1InteriorEnergy.far,clip,abs_of_nonneg h,max_eq_left h,le_refl]
  · refine le_add_of_nonneg_of_le (E1InteriorEnergy.far_nn _ _ _ _ _) ?_
    simp only [far,E1InteriorEnergy.far,clip,abs_of_nonpos h,
      max_eq_left (neg_nonneg.mpr h),le_refl]

end NonLocalLib.Application.E1.Osc

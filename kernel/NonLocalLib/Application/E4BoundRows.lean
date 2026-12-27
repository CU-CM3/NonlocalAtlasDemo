module

public import NonLocalLib.Application.E4BoundAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Local integrability of the cutoff error with the correct scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def row (J w : E → ℝ) (z : E × E) := J (z.1-z.2) * w z.1

theorem local_row (hj : Measurable J) (hi : Integrable J μ) (hn : ∀ x, 0 ≤ J x)
    (hw : Measurable w) (hi' : Integrable w (μ.restrict B)) (hw' : ∀ x, 0 ≤ w x) :
    let ν := μ.restrict B
    Integrable (row J w) (ν.prod ν) ∧
      (∫ z, row J w z ∂ν.prod ν) ≤ (∫ x, J x ∂μ) * (∫ x in B, w x ∂μ) := by
  let ν := μ.restrict B
  have hm : Measurable (row J w) := by unfold row; fun_prop
  have hn' (z : E × E) : 0 ≤ row J w z := mul_nonneg (hn _) (hw' _)
  have he (x : E) : (∫ y, row J w (x,y) ∂μ) = (∫ y, J y ∂μ) * w x := by
    simp only [row,integral_mul_const,integral_sub_left_eq_self]
  have h₁ : Integrable (row J w) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun x => (hi.comp_sub_left x).mul_const (w x)),?_⟩
    simp_rw [Real.norm_of_nonneg (hn' _),he]
    exact hi'.const_mul _
  have hν : ν.prod ν = (ν.prod μ).restrict (univ ×ˢ B) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  change Integrable (row J w) (ν.prod ν) ∧ _ ≤ _
  rw [hν]
  refine ⟨h₁.restrict,(setIntegral_le_integral h₁ (Eventually.of_forall hn')).trans_eq ?_⟩
  rw [integral_prod _ h₁]
  simp_rw [he,integral_const_mul]
  rfl

def bothRows (J w : E → ℝ) := row J w + row J w ∘ Prod.swap

theorem local_pair (hj : Measurable J) (hi : Integrable J μ) (hn : ∀ x, 0 ≤ J x)
    (hw : Measurable w) (hi' : Integrable w (μ.restrict B)) (hw' : ∀ x, 0 ≤ w x) :
    let ν := μ.restrict B
    Integrable (bothRows J w) (ν.prod ν) ∧
      (∫ z, bothRows J w z ∂ν.prod ν) ≤ 2 * (∫ x, J x ∂μ) * (∫ x in B, w x ∂μ) := by
  obtain ⟨h₁,h₂⟩ := local_row hj hi hn hw hi' hw'
  refine ⟨h₁.add h₁.swap,?_⟩
  rw [bothRows,Pi.add_def,integral_add h₁ h₁.swap]
  simp only [Function.comp_apply]
  rw [integral_prod_swap (row J w)]
  linarith only [h₂]

end NonLocalLib.Application.E4.Bound

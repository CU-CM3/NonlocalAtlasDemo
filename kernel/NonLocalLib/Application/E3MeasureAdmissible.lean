module

public import NonLocalLib.Application.E3MeasureIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Compact admissible tests from the difference of the two solutions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [μ.IsAddHaarMeasure] in
theorem tested_space (hp : 0 < p) (hb : 0 < b) (hβ : 0 < β)
    (hw : Space μ p a w) : Space μ p a (fun x => response b β (w x)) := by
  have ht := hw.measurable
  have hm : Measurable (fun x => response b β (w x)) := by
    unfold response level; fun_prop
  refine ⟨hm,?_,?_⟩
  · refine (hw.finite.const_mul ((2*(β/b))^p)).mono_nonneg
      ((continuous_abs.measurable.comp hm).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards with x
    have h := response_lip hb hβ (w x) 0
    rw [response_zero,sub_zero,sub_zero] at h
    exact (rpow_le_rpow (abs_nonneg _) h hp.le).trans_eq (mul_rpow (by positivity) (abs_nonneg _))
  refine (hw.seminorm.const_mul ((2*(β/b))^p)).mono_nonneg (by
    unfold density radial; apply Measurable.aestronglyMeasurable
    simp only [← Real.norm_eq_abs]
    exact ((measurable_fst.sub measurable_snd).norm.pow_const _).mul
      (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm.pow_const _))
      (Eventually.of_forall fun _ => mul_nonneg (rad_nn _ _) (by positivity)) ?_
  filter_upwards with z
  have h := rpow_le_rpow (abs_nonneg _) (response_lip hb hβ (w z.1) (w z.2)) hp.le
  rw [mul_rpow (by positivity) (abs_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h (rad_nn a (z.1-z.2))).trans_eq (mul_left_comm _ _ _)

def probe (B : Set E) (b β : ℝ) (w : E → ℝ) :=
  B.indicator (fun x => response b β (w x))

theorem probe_ok (hp : 1 < p) (hb : 0 < b) (hβ : 0 < β) (hw : Space μ p a w)
    (he : ∀ᵐ x ∂μ, x ∉ ball o r → w x = 0) :
    E1Admissible.Admissible μ (ball o r) p a 0 (probe (ball o r) b β w) ∧
    (probe (ball o r) b β w =ᵐ[μ] fun x => response b β (w x)) ∧
    tsupport (probe (ball o r) b β w) ⊆ closedBall o r ∧
    (∀ x, |probe (ball o r) b β w x| ≤ 1) := by
  have ht := tested_space (zero_lt_one.trans hp) hb hβ hw
  have hh : probe (ball o r) b β w =ᵐ[μ] fun x => response b β (w x) := by
    filter_upwards [he] with x hx
    by_cases hi : x ∈ ball o r
    · exact indicator_of_mem hi _
    rw [probe,indicator_of_notMem hi,hx hi,response_zero]
  refine ⟨⟨E4.Force.change_ae ht (ht.measurable.indicator measurableSet_ball) hh.symm,
    Eventually.of_forall fun _ hx => indicator_of_notMem hx _⟩,hh,?_,?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact ball_subset_closedBall (show x ∈ ball o r from by
      by_contra h;exact hx (indicator_of_notMem h _))
  intro x
  by_cases hi : x ∈ ball o r
  · rw [probe,indicator_of_mem hi]
    exact response_top hβ _ _
  rw [probe,indicator_of_notMem hi,abs_zero]
  exact zero_le_one

end NonLocalLib.Application.E3.MeasureData

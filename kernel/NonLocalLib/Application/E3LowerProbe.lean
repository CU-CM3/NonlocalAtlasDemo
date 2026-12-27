module

public import NonLocalLib.Application.E3LowerWeight
public import NonLocalLib.Application.E4GainExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Admissibility of the two nonnegative weak tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def probe (p β c : ℝ) (u φ : E → ℝ) := fun x => mask β c (u x)*φ x^p

omit [μ.IsAddHaarMeasure] in
theorem mask_space (hp : 0 < p) (hb : 0 < β) (hb' : β ≤ 1) (hc : 0 ≤ c)
    (hc' : c ≤ 1) [IsFiniteMeasure μ] (hw : Space μ p a w) :
    Space μ p a (fun x => mask β c (w x)) := by
  have hm : Measurable (fun x => mask β c (w x)) := by
    have := hw.measurable
    unfold mask level
    fun_prop
  refine ⟨hm,?_,?_⟩
  · refine (integrable_const ((2:ℝ)^p)).mono_nonneg
      ((continuous_abs.measurable.comp hm).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards with x
    have e := mask_bounds hb hc hc' (w x)
    rw [abs_of_nonneg (hc.trans e.1)]
    exact rpow_le_rpow (hc.trans e.1) e.2 hp.le
  refine hw.seminorm.mono_nonneg (by
    unfold E12Energy.density radial; apply Measurable.aestronglyMeasurable
    simp only [← Real.norm_eq_abs]
    exact ((measurable_fst.sub measurable_snd).norm.pow_const _).mul
      (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm.pow_const _))
      (Eventually.of_forall fun _ => mul_nonneg (rad_nn _ _) (by positivity)) ?_
  filter_upwards with z
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) (mask_lip hb hb' (w z.1) (w z.2) c) hp.le) (rad_nn _ _)

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem probe_pos (p : ℝ) (hb : 0 < β) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hφ : Ramp o r g φ) (u : E → ℝ) (x : E) : 0 ≤ probe p β c u φ x :=
  mul_nonneg (hc.trans (mask_bounds hb hc hc' _).1) (rpow_nonneg (hφ.pos x) _)

theorem probe_space (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hφ : Ramp o r g φ) (hu : Space (μ.restrict (ball o r)) p a u)
    (hg : Integrable (gain p a) μ) :
    Space μ p a (probe p β c u φ) ∧ HasCompactSupport (probe p β c u φ) ∧
      tsupport (probe p β c u φ) ⊆ ball o r := by
  have hp' := zero_lt_one.trans hp
  have ht : tsupport (probe p β c u φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    rw [probe,he,zero_rpow hp'.ne',mul_zero]
  refine ⟨?_,IsCompact.of_isClosed_subset hφ.compact (isClosed_tsupport _) ht,ht.trans hφ.inside⟩
  let _ : IsFiniteMeasure (μ.restrict (ball o r)) := ⟨by simp [measure_ball_lt_top]⟩
  exact E4.Gain.extend_product hp' (hφ.cut.power hp) measurableSet_ball
    (mask_space hp' hb hb' hc hc' hu) hg

end NonLocalLib.Application.E3.Lower

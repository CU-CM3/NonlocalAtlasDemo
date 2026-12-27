module

public import NonLocalLib.Application.E4ForceSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Energy membership of the saturated test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
def sat (t d : ℝ) (w : E → ℝ) (x : E) := saturate t d (w x)

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [NormedAddCommGroup E] [μ.IsAddHaarMeasure] in
theorem sat_meas (hw : Measurable w) (t d : ℝ) : Measurable (sat t d w) := by
  unfold sat saturate limitAt
  fun_prop

omit [μ.IsAddHaarMeasure] in
theorem sat_space (hp : 0 < p) (ht : 0 ≤ t) (hd : 0 < d)
    (hw : Space μ p a w) : Space μ p a (sat t d w) := by
  have hm := sat_meas hw.measurable t d
  refine ⟨hm,?_,?_⟩
  · refine (hw.finite.const_mul (2^p)).mono_nonneg
      ((continuous_abs.measurable.comp hm).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards with x
    have h := sat_lip t d (w x) 0
    rw [sat_zero hd (by simpa using ht : |(0:ℝ)| ≤ t),sub_zero,sub_zero] at h
    exact (rpow_le_rpow (abs_nonneg _) h hp.le).trans_eq (mul_rpow two_pos.le (abs_nonneg _))
  refine (hw.seminorm.const_mul (2^p)).mono_nonneg (by
    unfold density radial; apply Measurable.aestronglyMeasurable
    simp only [← Real.norm_eq_abs]
    exact ((measurable_fst.sub measurable_snd).norm.pow_const _).mul
      (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm.pow_const _))
      (Eventually.of_forall fun _ => mul_nonneg (rad_nn _ _) (by positivity)) ?_
  filter_upwards with z
  have h := rpow_le_rpow (abs_nonneg _) (sat_lip t d (w z.1) (w z.2)) hp.le
  rw [mul_rpow two_pos.le (abs_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h (rad_nn a (z.1-z.2))).trans_eq (mul_left_comm _ _ _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [μ.IsAddHaarMeasure] in
theorem change_ae [SFinite μ] (hw : Space μ p a w) (hu : Measurable u) (he : w =ᵐ[μ] u) :
    Space μ p a u := by
  refine ⟨hu,hw.finite.congr (he.mono fun x hx => by simp only [hx]),hw.seminorm.congr ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z hx hy
  change w z.1 = u z.1 at hx
  change w z.2 = u z.2 at hy
  rw [density,density,hx,hy]

end NonLocalLib.Application.E4.Force

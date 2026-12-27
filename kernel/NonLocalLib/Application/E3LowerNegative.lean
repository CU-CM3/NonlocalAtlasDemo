module

public import NonLocalLib.Application.E3LowerClimb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Negative tails of a locally nonnegative limit and its approximations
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

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem negative_remote (hp : 1 < p) (hm : Measurable u) (h : Remote μ p a u) :
    Remote μ p a (minus u) := by
  have ht : Remote μ p a (fun y => -u y) := by
    intro x r hr
    have he : far p a (fun y => -u y) x = far p a u x := by
      funext y;rw [far,far,abs_neg]
    rw [he]
    exact h x r hr
  intro x r hr
  have he : far p a (minus u) x = side p a (fun y => -u y) x := by
    funext y
    simp only [minus,far,side,shell,abs_of_nonneg (nonneg _)]
  rw [he]
  exact side_integrable hp hm.neg ht x hr

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem negative_fixed (hp : 1 < p) (hr : r ≤ R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) (σ : ℝ) :
    outside μ p σ (minus u) o r = outside μ p σ (minus u) o R := by
  unfold E4.Bound.outside
  rw [← integral_indicator measurableSet_ball.compl,← integral_indicator measurableSet_ball.compl]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hn] with y hy
  by_cases h : y ∈ ball o R
  · have hz : far p (dim E+σ) (minus u) o y = 0 := by
      rw [far,minus,clip,max_eq_right (neg_nonpos.mpr (hy h)),abs_zero,
        zero_rpow (sub_pos.mpr hp).ne',mul_zero]
    simp only [indicator,hz,ite_self]
  have h' : y ∉ ball o r := fun he => h (ball_subset_ball hr he)
  rw [indicator_of_mem (mem_compl h'),indicator_of_mem (mem_compl h)]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem negative_compare (hp : 1 < p) (hr : 0 < r) (o : E)
    (hu : Remote μ p (dim E+σ) (minus u)) (hv : Remote μ p (dim E+σ) (v-u)) :
    outside μ p σ (minus v) o r ≤ 2^(p-1)*(outside μ p σ (minus u) o r +
      outside μ p σ (v-u) o r) := by
  have hj := ((hu o r hr).add (hv o r hr)).const_mul ((2:ℝ)^(p-1))
  refine (integral_mono_of_nonneg (Eventually.of_forall (far_nn _ _ _ _)) hj ?_).trans_eq ?_
  · filter_upwards with y
    have h₀ : 0 ≤ minus u y := nonneg _
    have h₁ : |minus v y| ≤ |minus u y| + |(v-u) y| := by
      rw [abs_of_nonneg h₀,abs_of_nonneg (show 0 ≤ minus v y from nonneg _)]
      refine max_le ?_ (by positivity)
      simp only [Pi.sub_apply,minus,clip]
      linarith [neg_le_abs (v y-u y),le_max_left (-u y) (0:ℝ)]
    have h₂ := (rpow_le_rpow (abs_nonneg _) h₁ (sub_nonneg.mpr hp.le)).trans
      (sum_power (sub_nonneg.mpr hp.le) (abs_nonneg _) (abs_nonneg _))
    refine (mul_le_mul_of_nonneg_left h₂ (rad_nn (dim E+σ) (o-y))).trans_eq ?_
    simp only [Pi.add_apply,far]
    ring
  rw [integral_const_mul,Pi.add_def,integral_add (hu o r hr) (hv o r hr)]
  rfl

end NonLocalLib.Application.E3.Lower

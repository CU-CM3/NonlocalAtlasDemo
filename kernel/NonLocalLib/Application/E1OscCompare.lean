module

public import NonLocalLib.Application.E1OscLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Splitting tails at the previous radius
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

theorem compare_tail (hρ : 0 < ρ) (hR : 0 < R) (hs : ρ ≤ R)
    (hgain : Integrable (gain p (dim E+σ)) μ) (hu : Remote μ p (dim E+σ) u)
    (hn : ∀ y, 0 ≤ J y) (hm : 0 ≤ M)
    (h₁ : ∀ᵐ y ∂μ.restrict (ball o R), J y ≤ M*shell (dim E+σ) o y)
    (h₂ : ∀ y, J y ≤ M*shell (dim E+σ) o y + L*far p (dim E+σ) u o y) :
    (∫ y in (ball o ρ)ᶜ, J y ∂μ) ≤
      M*(ρ^(-σ)*price μ p σ) + L*outside μ p σ u o R := by
  let S := (ball o R)ᶜ
  let g := S.indicator (far p (dim E+σ) u o)
  have hS : MeasurableSet S := measurableSet_ball.compl
  have hg : Integrable g μ := (integrable_indicator_iff hS).mpr (hu o R hR)
  obtain ⟨hi,he⟩ := shell_estimate hρ hgain o
  have h₀ : ∀ᵐ y ∂μ, J y ≤ M*shell (dim E+σ) o y + L*g y := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp h₁] with y hy
    by_cases h : y ∈ ball o R
    · rw [show g y = 0 from indicator_of_notMem (show y ∉ S from fun h' => h' h) _,mul_zero,add_zero]
      exact hy h
    unfold g;rw [indicator_of_mem (show y ∈ S from h)]
    exact h₂ y
  have hj : (∫ y in (ball o ρ)ᶜ, g y ∂μ) = outside μ p σ u o R := by
    unfold g
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr
      (compl_subset_compl.mpr (ball_subset_ball hs))]
    rfl
  have hi' := hi.const_mul M
  have hg' := (hg.restrict (s := (ball o ρ)ᶜ)).const_mul L
  refine (integral_mono_of_nonneg (Eventually.of_forall hn) (hi'.add hg')
    (ae_restrict_of_ae h₀)).trans ?_
  rw [Pi.add_def,integral_add hi' hg',integral_const_mul,integral_const_mul,hj]
  exact add_le_add (mul_le_mul_of_nonneg_left he hm) le_rfl

end NonLocalLib.Application.E1.Osc

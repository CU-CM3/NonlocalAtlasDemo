module

public import NonLocalLib.Application.F2HarmonicSmoothed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · The weighted class in the introduction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E] [FiniteDimensional ℝ E]
def weighted (a : ℝ) (u : E → ℝ) (x : E) := |u x| / (1+‖x‖)^a

omit [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem weighted_local (ha : 0 ≤ a) (hu : Measurable u)
    (hi : Integrable (weighted a u) μ) : LocallyIntegrable u μ := by
  intro x
  let r := ‖x‖ + 1
  have h : x ∈ ball (0:E) r := by simp [r]
  refine ⟨_,isOpen_ball.mem_nhds h,?_⟩
  refine (hi.restrict.const_mul ((1+r)^a)).mono' hu.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hr : ‖y‖ ≤ r := (show ‖y‖ < r by simpa using hy).le
  have h₀ := rpow_le_rpow (by positivity : 0 ≤ 1+‖y‖) (add_le_add le_rfl hr) ha
  rw [Real.norm_eq_abs,weighted,mul_div_assoc',le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)

omit [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem weighted_remote (ha : 0 ≤ a) (hu : Measurable u)
    (hi : Integrable (weighted a u) μ) : Remote μ 2 a u := by
  have h₀ := weighted_local ha hu hi
  have ht : InTail μ 2 a u := by
    constructor
    · simp only [show (2:ℝ)-1=1 by norm_num,rpow_one]
      intro x
      obtain ⟨S,hS,hi'⟩ := h₀ x
      exact ⟨S,hS,(show Integrable u (μ.restrict S) from hi').abs⟩
    refine (hi.const_mul ((2:ℝ)^a)).mono_nonneg (show Measurable (weightAt 2 a u) by
      unfold weightAt;fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun _ => by unfold weightAt; positivity) ?_
    filter_upwards with y
    have h := sum_power ha zero_le_one (norm_nonneg y)
    rw [one_rpow] at h
    rw [weightAt,weighted,show (2:ℝ)-1=1 by norm_num,rpow_one,
      ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (u y))]
  exact fun o r hr => far_integrable ha hr hu ht o

omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E] in
theorem weighted_move (ha : 0 ≤ a) (u : E → ℝ) (x z : E) :
    |u (x-z)| / (1+‖x‖)^a ≤ weighted a u (x-z) * (1+‖z‖)^a := by
  have he : 1+‖x-z‖ ≤ (1+‖x‖)*(1+‖z‖) := by
    nlinarith [norm_sub_le x z,norm_nonneg x,norm_nonneg z]
  have hb := rpow_le_rpow (by positivity : 0 ≤ 1+‖x-z‖) he ha
  rw [mul_rpow (by positivity) (by positivity)] at hb
  rw [weighted,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (u (x-z)))]

end NonLocalLib.Application.F2.Harmonic

module

public import NonLocalLib.Application.F2HarmonicLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Controlling the action across separated regions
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

omit [μ.IsAddHaarMeasure] [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E]
theorem shell_two (ha : 0 ≤ a) (hR : 0 < R) (hx : x ∈ ball (0:E) R)
    (hy : y ∉ ball (0:E) (2*R)) :
    radial a (x-y) ≤ 2^a * shell a 0 y := by
  have hx' : ‖x‖ < R := by simpa using hx
  have hy' : 2*R ≤ ‖y‖ := by simpa using hy
  have h₁ : ‖y‖ ≤ 2*‖x-y‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
  have hx₀ : 0 < ‖x-y‖ := by linarith
  have hy₀ : 0 < ‖y‖ := by linarith
  have he := rpow_le_rpow hy₀.le h₁ ha
  rw [mul_rpow (by norm_num) hx₀.le] at he
  rw [shell,radial,radial,zero_sub,norm_neg,rpow_neg hx₀.le,rpow_neg hy₀.le,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact he

theorem crossing_le (ha : 0 ≤ a) (hR : 0 < R)
    (ht : tsupport η ⊆ ball (0:E) R)
    (hu : ∀ z ∈ ball (0:E) (2*R), |u z| ≤ M)
    (hx : x ∈ ball (0:E) (2*R)) (hy : y ∉ ball (0:E) (2*R)) :
    ‖action 2 a u η (x,y)‖ ≤
      2^a * (|η x| * (M * shell a 0 y + far 2 a u 0 y)) := by
  have hy' : η y = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
    hy (ball_subset_ball (by linarith : R ≤ 2*R) (ht h)))
  rw [action_eq,hy',sub_zero,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (rad_nn _ _)]
  by_cases h : η x = 0
  · simp [h]
  have h₀ := shell_two ha hR (ht (subset_tsupport η (show x ∈ Function.support η from h))) hy
  have h₁ := (abs_sub (u x) (u y)).trans (add_le_add (hu x hx) le_rfl)
  have h₂ := mul_le_mul h₀ h₁ (abs_nonneg _)
    (mul_nonneg (by positivity) (rad_nn _ _))
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_eq ?_
  rw [far,show (2:ℝ)-1=1 by norm_num,rpow_one]
  unfold shell
  ring

end NonLocalLib.Application.F2.Harmonic

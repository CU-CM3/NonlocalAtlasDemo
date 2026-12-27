module

public import NonLocalLib.Application.E4ForceHandle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Paying the transition annulus with an integrable kernel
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

omit [NormedSpace ℝ E] [BorelSpace E]

def expense (p : ℝ) : ℝ := p^p*4^p

theorem expense_nn (hp : 0 < p) : 0 ≤ expense p := by unfold expense;positivity

theorem bridge (hp : 1 < p) (hφ : Ramp 0 1 (1/4) φ) (hx : |u x| ≤ 1) (hy : |u y| ≤ 1)
    (a : ℝ) :
    ((ball (0:E) (1/2) ×ˢ ball 0 (1/2)).indicator (density p a u)) (x,y) ≤
      action p a u (handle p u φ) (x,y) + expense p * gain p a (x-y) := by
  have hp' := zero_lt_one.trans hp
  have hn := mul_nonneg (expense_nn hp') (gain_pos p a (x-y))
  have he : action p a u (handle p u φ) (x,y) =
      radial a (x-y)*(flux p (u x) (u y) * (u x*φ x^p-u y*φ y^p)) := by
    simp only [action,test,gradient,kernel,handle,signed_id hx,signed_id hy,mul_assoc]
  rw [he]
  by_cases h : (x,y) ∈ ball (0:E) (1/2) ×ˢ ball 0 (1/2)
  · have hi : ball (0:E) (1/2) ⊆ ball 0 (1-2*(1/4)) := ball_subset_ball (by norm_num)
    rw [indicator_of_mem h,hφ.inner x (hi h.1),hφ.inner y (hi h.2),one_rpow,
      mul_one,mul_one,work hp]
    exact le_add_of_nonneg_right hn
  rw [indicator_of_notMem h]
  have h₀ := mul_nonneg (rad_nn a (x-y)) (mixed_work hp hx hy (hφ.pos x) (hφ.pos y))
  have h₁ := Gain.cut_gap (by norm_num : (0:ℝ) < 1/4) (by norm_num) (hφ.control x y)
  rw [show min ‖x-y‖ 1/(1/4:ℝ) = 4*min ‖x-y‖ 1 by ring] at h₁
  have h₂ := rpow_le_rpow (abs_nonneg _) h₁ hp'.le
  rw [mul_rpow (by norm_num) (by positivity)] at h₂
  rw [mul_add] at h₀
  refine h₀.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (rad_nn a (x-y))).trans_eq (by unfold gain expense;ring)

end NonLocalLib.Application.E4.Force

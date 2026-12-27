module

public import NonLocalLib.Application.E3LowerDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A pointwise alternative inside the adaptive ball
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

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E]

omit [MeasurableSpace E] in
theorem partner (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1)
    (ha : 0 ≤ a) (hr : 0 < r) (hxy : y ∈ ball x r) (hK : shell a x y ≤ K₀ x y)
    (hx : 0 ≤ u x) (hy : 0 ≤ u y) (hφ : φ x = 1) (hψ : φ y = 1) :
    level (u x)^(p-1) ≤ 2^(p-1)*level (u y)^(p-1) +
      toll p β*level (u x)^β*r^a*|work p β 0 K₀ u φ (x,y)| := by
  have h₀ := level_pos (u x)
  have h₁ := level_pos (u y)
  have h₂ := toll_pos p hb
  by_cases h : level (u x) ≤ 2*level (u y)
  · have hg := rpow_le_rpow h₀.le h (sub_nonneg.mpr hp.le)
    rw [mul_rpow two_pos.le h₁.le] at hg
    exact le_add_of_le_of_nonneg hg (by positivity)
  have h₃ := lt_of_not_ge h
  have h₄ : u y < u x := by
    rw [level_eq hx,level_eq hy] at h₃
    linarith
  have h₅ := norm_sub_pos_iff.mpr (show x ≠ y from fun e => h₄.ne (congrArg u e.symm))
  have h₆ : ‖x-y‖ ≤ r := by rw [← dist_eq_norm, dist_comm];exact (mem_ball.mp hxy).le
  have hk : 1 ≤ r^a*K₀ x y := by
    have h₇ : 0 ≤ shell a x y := rad_nn _ _
    refine le_trans (le_of_eq ?_) (mul_le_mul (rpow_le_rpow h₅.le h₆ ha) hK h₇ (by positivity))
    rw [shell,radial,rpow_neg h₅.le,mul_inv_cancel₀ (by positivity)]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h₈ := drop_cost hp hb hb' h₁ h₃.le hr hk
  simp only [work,test,gradient,PowerTest.positive hp h₄.le,probe,mask,hφ,hψ,one_rpow,
    mul_one,zero_add]
  rw [show level (u x)-level (u y) = u x-u y by rw [level_eq hx,level_eq hy];ring] at h₈
  exact h₈

end NonLocalLib.Application.E3.Lower

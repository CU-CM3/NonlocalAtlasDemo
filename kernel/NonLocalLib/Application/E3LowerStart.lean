module

public import NonLocalLib.Application.E3LowerRaise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The first, low moment for normalized solutions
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def startCost (μ : Measure E) (p A : ℝ) := 2^(p-1)*(unitVol μ + A)

theorem initial_moment (hp : 1 < p) (h : Normal μ Ω p σ L K₀ f u o R)
    (hA : LowMoment μ p σ L A)
    (hl : ¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), 1/2 ≤ u x) :
    Lift μ u o R R (p-1) (startCost μ p A) := by
  have hR := h.radius
  have he := hA Ω K₀ u f o R 1 h.sol h.source h.inside hR one_pos h.sign
    (by rw [one_rpow];exact h.tail) hl
  rw [one_rpow,mul_one] at he
  let _ := finite_ball μ o R
  have hp' := sub_pos.mpr hp
  have hu := h.sol.measurable
  have h₀ := h.sol.inside _ _ h.inside
  obtain ⟨hi,_⟩ := smaller_moment hu hp' (by linarith : p-1 ≤ p) one_pos h₀.finite
  have hj := integrable_const (μ:=μ.restrict (ball o R)) (1:ℝ)
  have hk := (hj.add hi).const_mul ((2:ℝ)^(p-1))
  have h₁ (x : E) : level (u x)^(p-1) ≤ 2^(p-1)*(1+|u x|^(p-1)) := by
    refine (rpow_le_rpow (level_pos _).le (show level (u x) ≤ 1+|u x| from
      add_le_add_right (max_le (le_abs_self _) (abs_nonneg _)) _) hp'.le).trans ?_
    simpa using sum_power hp'.le zero_le_one (abs_nonneg (u x))
  have h₂ : Integrable (fun x => level (u x)^(p-1)) (μ.restrict (ball o R)) :=
    hk.mono_nonneg (by apply Measurable.aestronglyMeasurable; unfold level;fun_prop)
      (Eventually.of_forall fun _ => rpow_nonneg (level_pos _).le _) (Eventually.of_forall h₁)
  refine ⟨h₂,(integral_mono h₂ hk h₁).trans ?_⟩
  rw [integral_const_mul,Pi.add_def,integral_add hj hi,setIntegral_const,
    smul_eq_mul,mul_one,volume_formula μ o hR]
  unfold startCost
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity :
    0 ≤ (2:ℝ)^(p-1))).trans_eq (by ring)

end NonLocalLib.Application.E3.Lower

module

public import NonLocalLib.Application.E3ExcessAtRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Power decay of the global excess before integrating over radii
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

def Power (μ : Measure E) (p σ L α W : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R r : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o R ⊆ Ω → 0 < r → r ≤ R →
    globalValue μ p σ u o r ≤ W*(r/R)^α*globalValue μ p σ u o R

theorem power_decay (h : Family μ p σ L θ α C) :
    ∃ W > (0:ℝ), Power μ p σ L α W := by
  obtain ⟨D,hD,hd⟩ := from_band h
  obtain ⟨A,hA,ha⟩ := entry μ h.exp h.order h.upper L
  obtain ⟨K,hK,hk⟩ := nearby h.exp h.order h.upper μ L
  let W := max (D*A) K
  have hW := hK.trans_le (le_max_right (D*A) K)
  refine ⟨W*2^α,by unfold W;positivity,?_⟩
  intro Ω K₀ u o R r hu hi hr hr'
  have hR := hr.trans_le hr'
  have h₀ := global_nn μ p σ u o hR
  rw [mul_assoc W,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  rcases le_total r (R/2) with hh|hh
  · apply remove_height h₀
    intro H hH h₁
    have h₂ := ha Ω K₀ u o R H hu hi hR hH h₁
    have h₃ := hd Ω K₀ u o (R/2) r _ _ hu
      ((ball_subset_ball (half_le_self hR.le)).trans hi) (half_pos hR) hr hh (mul_pos hA hH) h₂
    rw [show r/(R/2) = 2*(r/R) by ring] at h₃
    refine h₃.trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left (D*A) K) (by positivity)) hH.le)
  have h₁ : 1 ≤ 2*(r/R) := by rw [← mul_div_assoc,one_le_div hR];linarith
  refine (hk Ω K₀ u o R r hu hi hr hr' (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_mul_of_one_le_right hW.le (one_le_rpow h₁ h.power.le))) h₀

#print axioms power_decay

end NonLocalLib.Application.E3.Excess

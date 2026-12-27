module

public import NonLocalLib.Application.E3LowerAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Truncated potential controlled by a finite sum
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

open E4.Bound hiding rad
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


omit [FiniteDimensional ℝ E] [BorelSpace E]
open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem SmallRatio.shells (h : SmallRatio p σ l) (hp : 1 < p) (hs : σ < dim E)
    (hR : 0 < R) (ν : Measure E) [IsFiniteMeasure ν] (o : E) (i : ℕ) :
    let F := MeasureData.density ν p σ o
    IntegrableOn F (Ioc (rad l R i/4) (R/4)) volume ∧
      (∫ t in Ioc (rad l R i/4) (R/4), ‖F t‖) ≤
      thickness (dim E) p σ l * stack (atom ν p σ o) l R i := by
  intro F
  induction i with
  | zero => simp [MeasureData.rad_zero,stack]
  | succ i ih =>
    obtain ⟨hi,hb⟩ := single_shell hp hs h.1 h.lt.le (h.pos hR i) ν o
    have h₀ := mul_le_of_le_one_left (div_nonneg (h.pos hR i).le
      (by norm_num : (0:ℝ) ≤ 4)) h.lt.le
    have h₁ := div_le_div_of_nonneg_right (h.le hR i) (by norm_num : (0:ℝ) ≤ 4)
    rw [MeasureData.rad_next,mul_div_assoc,← Ioc_union_Ioc_eq_Ioc h₀ h₁]
    refine ⟨hi.union ih.1,?_⟩
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.norm ih.1.norm,
      stack,add_comm (stack _ _ _ _),mul_add]
    exact add_le_add hb ih.2

end NonLocalLib.Application.E3.Lower

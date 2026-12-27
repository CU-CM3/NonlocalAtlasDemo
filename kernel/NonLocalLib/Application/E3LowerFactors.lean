module

public import NonLocalLib.Application.E3LowerIterate
public import NonLocalLib.Application.E3LowerMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Uniform constants for all nonnegative approximations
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

structure Factors (μ : Measure E) (p σ L : ℝ) where
  l : ℝ
  C : ℝ
  A : ℝ
  P : ℝ
  D : ℝ
  fee : Pricing μ p σ (contrast L) l C A
  pos : 0 < P
  high : SubHigh μ p σ (contrast L) P
  mult : 1 ≤ D
  initial : 2^(p-1)*(2^σ+1) ≤ D^(p-1)

def Factors.left (h : Factors μ p σ L) := penalty (dim E) p σ h.C*(1+h.A)
def Factors.right (h : Factors μ p σ L) :=
  penalty (dim E) p σ h.C*h.D+h.left*h.P*h.D

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem Factors.left_pos (h : Factors μ p σ L) : 0 < h.left := by
  have := h.fee.extra
  have := rootCost_pos (dim E) p σ h.fee.cost
  unfold Factors.left penalty
  positivity

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem Factors.right_pos (h : Factors μ p σ L) : 0 < h.right := by
  have := h.pos
  have := h.left_pos
  have := zero_lt_one.trans_le h.mult
  have := rootCost_pos (dim E) p σ h.fee.cost
  unfold Factors.right penalty
  positivity

theorem factors (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L) :
    Nonempty (Factors μ p σ L) := by
  have h₀ := one_le_mul_of_one_le_of_one_le hL hL
  have h₁ : 1 ≤ contrast L := one_le_mul_of_one_le_of_one_le h₀ h₀
  obtain ⟨l,C,A,h⟩ := pricing μ hp hs hs' hl h₁
  obtain ⟨P,hP,hp₀⟩ := sub_high μ hp hs hs' (contrast L)
  obtain ⟨D,hD,hd⟩ := pick_power hp (2^(p-1)*(2^σ+1))
  exact ⟨l,C,A,P,D,h,hP,hp₀,hD,hd⟩

end NonLocalLib.Application.E3.Lower

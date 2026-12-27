module

public import NonLocalLib.Application.E2HarnackWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Scaled cost of a test with width R/8
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

def cost8 (μ : Measure E) (p σ L T : ℝ) :=
  2*loss (dim E+σ) L 8 * unitVol μ * T +
    L * bulkCoeff μ p σ * 8^(stretch (dim E) p σ) * unitVol μ

omit [Nontrivial E] [BorelSpace E] in
theorem cost8_nn (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) (σ : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T₀) : 0 ≤ cost8 μ p σ L T₀ := by
  have := unit_pos μ
  have := bulk_nn μ p σ hp
  unfold cost8 loss
  positivity

omit [Nontrivial E] [BorelSpace E] in
theorem test_cost (hp : 1 < p) (hL : 0 ≤ L) (hR : 0 < R) (hh : 0 < h)
    (hJ : 0 ≤ Y) (hj : Y ≤ unitVol μ * R^(dim E) * h^p)
    (hw : W ≤ unitVol μ * R^(dim E) * h) (hg : 0 ≤ G) (ht : R^σ * G ≤ T₀*h^(p-1)) :
    R^σ * (2 * loss (dim E+σ) L 8 * W * G + L * debt μ p σ (R/8) * Y) ≤
      cost8 μ p σ L T₀ * R^(dim E) * h^p := by
  have hv := unit_pos μ
  have hb := bulk_nn μ p σ (zero_lt_one.trans hp)
  have h₀ := mul_le_mul hw ht (by positivity) (by positivity)
  have h₁ := mul_le_mul (bulk_cancel hp hR (by norm_num : (1:ℝ) ≤ 8) μ σ) hj hJ (by positivity)
  have h₂ : R^σ * (debt μ p σ (R/8) * Y) ≤
      bulkCoeff μ p σ * 8^(stretch (dim E) p σ) * (unitVol μ * R^(dim E) * h^p) := by
    apply (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hR.le σ)).trans_eq
    rw [rpow_neg hR.le];field_simp
  rw [mul_assoc (unitVol μ * R^(dim E)),mul_left_comm h T₀,
    mul_comm h (h^(p-1)),← split_power hp hh.le] at h₀
  have hl : 0 ≤ 2 * loss (dim E+σ) L 8 := by unfold loss; positivity
  unfold cost8
  linarith only [mul_le_mul_of_nonneg_left h₀ hl,mul_le_mul_of_nonneg_left h₂ hL]

end NonLocalLib.Application.E2.Harnack

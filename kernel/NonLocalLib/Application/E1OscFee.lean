module

public import NonLocalLib.Application.E1OscHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Comparing the lower set with the three costs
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

omit [BorelSpace E]

def bonus (μ : Measure E) (p σ : ℝ) :=
  sourceCoeff p * (3:ℝ)^(-(dim E+σ)) * unitVol μ / 2

def fee (μ : Measure E) (p σ L T : ℝ) :=
  2^p * (2 * loss (dim E+σ) L 4 * unitVol μ * T +
    L * bulkCoeff μ p σ * 4^(stretch (dim E) p σ) * unitVol μ) +
    sourceCoeff p * (1+unitVol μ)

theorem bonus_pos (μ : Measure E) [μ.IsAddHaarMeasure] (p σ : ℝ) : 0 < bonus μ p σ := by
  have := unit_pos μ
  unfold bonus sourceCoeff
  positivity

theorem fee_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) (σ : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T₀) : 0 < fee μ p σ L T₀ := by
  have := unit_pos μ
  have := bulk_nn μ p σ hp
  unfold fee sourceCoeff loss
  positivity

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem claim_credit (hR : 0 < R) (hV : 0 < V) (hW : 0 ≤ W)
    (hm : capacity μ R ≤ m) (p σ : ℝ) :
    bonus μ p σ * V^(p-1) * W ≤
      R^σ * (sourceCoeff p * credit p (dim E+σ) R V * W * m) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ sourceCoeff p * credit p (dim E+σ) R V * W by
      unfold credit sourceCoeff; positivity)) (rpow_nonneg hR.le σ))
  rw [bonus,credit,capacity,mul_rpow (by norm_num : (0:ℝ) ≤ 3) hR.le,
    rpow_neg hR.le,rpow_add hR]
  field_simp

theorem claim_fee (hp : 1 < p) (hL : 0 ≤ L) (hR : 0 < R) (hh : 0 < h)
    (hJ : 0 ≤ Y) (hj : Y ≤ unitVol μ * R^(dim E) * h^p)
    (hw : W ≤ unitVol μ * R^(dim E) * h) (hg : 0 ≤ G) (ht : R^σ * G ≤ T₀*h^(p-1))
    (hf : R^σ * X ≤ (1+unitVol μ)*R^(dim E)*h^p) :
    R^σ * (2^p * (2 * loss (dim E+σ) L 4 * W * G + L * debt μ p σ (R/4) * Y) +
      sourceCoeff p * X) ≤ fee μ p σ L T₀ * R^(dim E) * h^p := by
  have hv := unit_pos μ
  have hb := bulk_nn μ p σ (zero_lt_one.trans hp)
  have h₀ := mul_le_mul hw ht (by positivity) (by positivity)
  have h₁ := mul_le_mul (bulk_cancel hp hR (by norm_num : (1:ℝ) ≤ 4) μ σ) hj hJ (by positivity)
  have h₂ : R^σ * (debt μ p σ (R/4) * Y) ≤
      bulkCoeff μ p σ * 4^(stretch (dim E) p σ) * (unitVol μ * R^(dim E) * h^p) := by
    apply (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hR.le σ)).trans_eq
    rw [rpow_neg hR.le];field_simp
  rw [mul_assoc (unitVol μ * R^(dim E)),mul_left_comm h T₀,
    mul_comm h (h^(p-1)),← split_power hp hh.le] at h₀
  have hl : 0 ≤ (2:ℝ)^p * (2 * loss (dim E+σ) L 4) := by unfold loss; positivity
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left h₀ hl,
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^p * L),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ sourceCoeff p by unfold sourceCoeff; positivity)]

end NonLocalLib.Application.E1.Osc

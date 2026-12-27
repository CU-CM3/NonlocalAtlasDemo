module

public import NonLocalLib.Application.E4BoundCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Rescaling the cutoff and tail costs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def stretch (N p σ : ℝ) := (N+σ)+(p-1)
def tailCoeff (N σ τ : ℝ) := 2*2^(N+σ)*τ^(-σ)
def bulkCoeff (μ : Measure E) (p σ : ℝ) := constant p * 2 * price μ p σ
def priceCoeff (μ : Measure E) (p σ τ : ℝ) :=
  2^p * (2*tailCoeff (dim E) σ τ + bulkCoeff μ p σ)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem bulk_nn (μ : Measure E) (p σ : ℝ) (hp : 0 < p) : 0 ≤ bulkCoeff μ p σ :=
  mul_nonneg (by unfold constant;positivity) (integral_nonneg (gain_pos _ _))

theorem price_nn (μ : Measure E) (hp : 0 < p) (σ : ℝ) (hτ : 0 < τ) :
    0 ≤ priceCoeff μ p σ τ :=
  mul_nonneg (by positivity) (add_nonneg (by unfold tailCoeff;positivity) (bulk_nn μ _ _ hp))

theorem tail_cancel (hp : 1 < p) (hτ : 0 < τ) (hH : 0 < H) (hR : 0 < R)
    (hd : 1 ≤ d) (σ : ℝ) (u : E → ℝ) (o : E)
    (hT : tailSize μ p σ u o (τ*R) ≤ H) :
    (2*(2*d)^(dim E+σ)*(H/d)^(-(p-1))) * outside μ p σ u o (τ*R) ≤
      tailCoeff (dim E) σ τ * d^(stretch (dim E) p σ) * R^(-σ) := by
  have hd' := zero_lt_one.trans_le hd
  have h₁ := rpow_le_rpow (tail_nn _ _ _ _ _ (mul_pos hτ hR)) hT (sub_nonneg.mpr hp.le)
  rw [tail_power hp (mul_pos hτ hR)] at h₁
  have h₂ := (le_div_iff₀' (by positivity : 0 < (τ*R)^σ)).mpr h₁
  apply (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 2*(2*d)^(dim E+σ)*(H/d)^(-(p-1)))).trans_eq
  unfold tailCoeff stretch
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd'.le,div_rpow hH.le hd'.le,
    mul_rpow hτ.le hR.le,rpow_add hd' (dim E+σ) (p-1),rpow_neg hH.le,rpow_neg hd'.le,
    rpow_neg hτ.le,rpow_neg hR.le]
  have h₃ := rpow_pos_of_pos hH (p-1)
  have h₄ := rpow_pos_of_pos hd' (p-1)
  field_simp

theorem bulk_cancel (hp : 1 < p) (hR : 0 < R) (hd : 1 ≤ d)
    (μ : Measure E) (σ : ℝ) :
    debt μ p σ (R/d) ≤ bulkCoeff μ p σ * d^(stretch (dim E) p σ) * R^(-σ) := by
  have hd' := zero_lt_one.trans_le hd
  have he : σ ≤ stretch (dim E) p σ := by
    unfold stretch
    linarith [show 0 ≤ dim E from Nat.cast_nonneg _]
  have h : debt μ p σ (R/d) = bulkCoeff μ p σ * d^σ * R^(-σ) := by
    unfold debt bulkCoeff
    rw [div_rpow hR.le hd'.le,rpow_neg hd'.le,div_inv_eq_mul]
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hd he) (bulk_nn μ _ _ (zero_lt_one.trans hp))) (by positivity)

end NonLocalLib.Application.E4.Bound

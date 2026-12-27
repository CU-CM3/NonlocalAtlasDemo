module

public import NonLocalLib.Application.E4BoundFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Rescaling the right hand side at the working radius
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

omit [BorelSpace E] in
theorem Works.scaled (hw : Works μ p σ b τ Z d) (hR : 0 < R) (hH : 0 < H)
    (hn : 0 ≤ F) (hF : R^(σ-dim E*b)*F ≤ H^(p-1)) :
    weightCost μ p σ b * F * width R d Z ^ (σ-dim E*b) ≤
    (unitVol μ / 2)^b * massRatio (dim E) * height H d ^ (p-1) := by
  have hd := zero_lt_one.trans_le hw.scale
  have hv := unit_pos μ
  have hm := mass_pos (dim E)
  have h := mul_le_mul hw.load hF (by positivity) (by positivity)
  rw [width,height,div_rpow hR.le (by positivity),div_rpow hH.le (by positivity)]
  field_simp
  linarith only [h]

omit [BorelSpace E] in
theorem from_scaled (hρ : 0 < ρ) (hV : 0 < V)
    (h : weightCost μ p σ b * F * ρ^(σ-dim E*b) ≤
    (unitVol μ / 2)^b * massRatio (dim E) * V^(p-1)) :
    4*(ρ^σ*(rowFactor μ*sourceCoeff p)*work μ p σ b F ρ V) ≤ budget μ p ρ V := by
  have hm := capacity_pos μ hρ
  have hv := unit_pos μ
  have h₁ : ρ^(σ-dim E*b)*ρ^(dim E*b) = ρ^σ := by rw [← rpow_add hρ, sub_add_cancel]
  have h₂ : (unitVol μ / 2)^b*ρ^(dim E*b) = (capacity μ ρ)^b := by
    rw [rpow_mul hρ.le, ← mul_rpow (by positivity) (by positivity), capacity]
    congr 1
    ring
  have h₃ : (capacity μ ρ)^b * (capacity μ ρ)^(1-b) = capacity μ ρ := by
    rw [← rpow_add hm, add_sub_cancel, rpow_one]
  have h₄ : V^(p-1)*V = V^p := by rw [← rpow_add_one hV.ne', sub_add_cancel]
  calc
    _ = weightCost μ p σ b * F * (ρ^(σ-dim E*b)*ρ^(dim E*b)) *
        (capacity μ ρ)^(1-b) * V := by rw [h₁,weightCost,work];ring
    _ ≤ _ := by
      rw [← mul_assoc (weightCost μ p σ b * F)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (rpow_nonneg hρ.le (dim E*b)))
          (rpow_nonneg hm.le (1-b))) hV.le).trans_eq ?_
      calc
        _ = ((unitVol μ / 2)^b * ρ^(dim E*b)) * (capacity μ ρ)^(1-b) *
              massRatio (dim E) * (V^(p-1)*V) := by ring
        _ = _ := by rw [h₂,h₃,h₄,budget]

end NonLocalLib.Application.E4.Bound

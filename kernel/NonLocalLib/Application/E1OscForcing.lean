module

public import NonLocalLib.Application.E1OscAdvance
public import NonLocalLib.Application.E1OscRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Only the forcing multiplier depends on the source integrability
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

variable [Nontrivial E]
omit [BorelSpace E]

theorem data_budget {a m w X : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hR : 0 < R) (hH : 0 < H) (hd : 0 < d) (hX : 0 < X) (hF : 0 ≤ F)
    (hc : w*m ≤ a*P) (h : P*R^γ*F ≤ H^(p-1)) (hy : (d^2)^(p-1) ≤ m*X^γ) :
    w*F*(R/X)^γ ≤ a*(height H d)^(p-1) := by
  rw [div_rpow hR.le hX.le,height,div_rpow hH.le (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hy (show 0 ≤ w*F*R^γ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ F*R^γ*X^γ by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ a*X^γ by positivity)
  field_simp
  linarith only [h₁,h₂,h₃]

theorem Scheme.forcing (hs : Scheme μ p σ A D Z) (hp : 1 < p)
    (hb : b ≤ 1) (hg : dim E*b < σ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ R H F : ℝ, 0 < R → 0 < H → 0 ≤ F →
      P*R^(σ-dim E*b)*F ≤ H^(p-1) → ∀ i : ℕ,
       4*(gap μ p Z D R i ^ σ * (rowFactor μ*sourceCoeff p)*
         work μ p σ b F (gap μ p Z D R i) (height H (scale D i))) ≤
       budget μ p (gap μ p Z D R i) (height H (scale D i)) := by
  let a := (unitVol μ / 2)^b * massRatio (dim E)
  have ha : 0 < a := mul_pos (rpow_pos_of_pos (half_pos (unit_pos μ)) _) (mass_pos _)
  have hp' := zero_lt_one.trans hp
  have hγ := sub_pos.mpr hg
  obtain ⟨M,hM,h₁⟩ := bend_budget (dim_pos (E := E)) hp' hγ D
  have hw : 0 ≤ weightCost μ p σ b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rowFactor_pos μ).le)
      (by unfold sourceCoeff;positivity)) (layerCost_pos dim_pos hp hb hg).le
  let P := max 1 (weightCost μ p σ b * M / a)
  have hc : weightCost μ p σ b * M ≤ a*P :=
    (div_le_iff₀ ha).mp (le_max_right _ _ : _ ≤ P) |>.trans_eq (mul_comm _ _)
  refine ⟨P,le_max_left _ _,?_⟩
  intro R H F hR hH hF h i
  have hd := zero_lt_one.trans_le (hs.at i)
  refine from_scaled (hs.gpos hp' hR i) (height_pos hH hd) ?_
  refine data_budget ha hw hR hH hd (hs.den_pos hp' i) hF hc h ?_
  have hl : bend (dim E) p i ≤ den (dim E) p Z D i :=
    le_mul_of_one_le_left (zero_le_one.trans (bend_ge dim_pos hp' i))
      (one_le_rpow (hs.at i) (zero_le_one.trans hs.power))
  exact (h₁ i).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans (bend_ge dim_pos hp' i)) hl hγ.le) (zero_le_one.trans hM))

#print axioms Scheme.forcing

end NonLocalLib.Application.E1.Osc

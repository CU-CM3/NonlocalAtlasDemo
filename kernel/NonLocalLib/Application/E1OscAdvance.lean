module

public import NonLocalLib.Application.E1OscWidths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · The accelerated widths preserve the induction step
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

theorem Scheme.next (hs : Scheme μ p σ A D Z) (hp : 0 < p) (hR : 0 < R)
    (hH : 0 < H) (i : ℕ) :
    budget μ p (gap μ p Z D R i) (height H (scale D i)) ≤ goal μ p Z D R H (i+1) := by
  have hd := zero_lt_one.trans_le (hs.at i)
  have hm := capacity_pos μ (hs.gpos hp hR i)
  have he : capacity μ (gap μ p Z D R (i+1)) = capacity μ (gap μ p Z D R i) /
      (((2:ℝ)^Z)^(dim E) * ((2:ℝ)^i)^p) := by
    have h₁ := hs.den_pos hp i
    have h₂ := hs.den_pos hp (i+1)
    unfold capacity gap
    rw [div_rpow hR.le h₂.le,div_rpow hR.le h₁.le,den_power dim_pos hp hs.pos]
    ring
  have ht : (scale D i ^ 2)^p = (scale D i ^ p)^2 := by
    rw [← rpow_natCast_mul hd.le,mul_comm, rpow_mul_natCast hd.le]
  have hb : massRatio (dim E) * ((2:ℝ)^Z)^(dim E) * 2^p * ((2:ℝ)^i)^p ≤ scale D i ^ p := by
    rw [scale,mul_rpow hs.pos.le (by positivity)]
    exact mul_le_mul_of_nonneg_right hs.step (by positivity)
  rw [budget,goal,he,scale_next,height,div_rpow hH.le (by positivity),ht,
    div_rpow hH.le (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
  field_simp
  linarith only [hb]

theorem Scheme.bulk_estimate (hs : Scheme μ p σ A D Z) (hp : 0 < p) (hσ : 0 < σ)
    (hA : 0 ≤ A) (hR : 0 < R) (hH : 0 < H) (i : ℕ) (hJ : K ≤ goal μ p Z D R H i) :
    4*(gap μ p Z D R i ^ σ * (rowFactor μ *
      (A * (scale D i)^(stretch (dim E) p σ) * R^(-σ) * K))) ≤
      budget μ p (gap μ p Z D R i) (height H (scale D i)) := by
  have hd := zero_lt_one.trans_le (hs.at i)
  have hv := rowFactor_pos μ
  have hn := hs.den_pos hp i
  have hm := capacity_pos μ (hs.gpos hp hR i)
  have hg := hs.gpos hp hR i
  have h₀ : scale D i ^ Z ≤ den (dim E) p Z D i :=
    le_mul_of_one_le_right (by positivity) (bend_ge dim_pos hp _)
  have hb := (hs.bulk _ (scale_ge hs.pos i)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₀ hσ.le) (mass_pos _).le)
  rw [rpow_add hd] at hb
  have ht : (scale D i ^ 2)^p = (scale D i ^ p)^2 := by
    rw [← rpow_natCast_mul hd.le,mul_comm, rpow_mul_natCast hd.le]
  have he : gap μ p Z D R i ^ σ = R^σ/(den (dim E) p Z D i)^σ :=
    div_rpow hR.le hn.le _
  have hu : 0 ≤ A * (scale D i)^(stretch (dim E) p σ) * R^(-σ) := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hJ hu) hv.le) (rpow_nonneg hg.le σ)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [goal,budget,height,div_rpow hH.le hd.le,div_rpow hH.le (by positivity),ht,he,rpow_neg hR.le]
  field_simp
  linarith only [hb]

end NonLocalLib.Application.E1.Osc

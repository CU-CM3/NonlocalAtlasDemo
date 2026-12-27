module

public import NonLocalLib.Application.E4BoundSelect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From one moment target to the next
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

theorem width_pos (hR : 0 < R) (hd : 0 < d) (Z : ℝ) : 0 < width R d Z :=
  div_pos hR (rpow_pos_of_pos hd _)

theorem width_le (hR : 0 < R) (hd : 1 ≤ d) (hZ : 1 ≤ Z) : width R d Z ≤ R/d := by
  apply div_le_div_of_nonneg_left hR.le (zero_lt_one.trans_le hd)
  simpa using rpow_le_rpow_of_exponent_le hd hZ

theorem height_pos (hH : 0 < H) (hd : 0 < d) : 0 < height H d :=
  div_pos hH (by positivity)

omit [BorelSpace E] in
theorem target_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R) (hH : 0 < H)
    (hd : 0 < d) (p Z : ℝ) : 0 < target μ p R H Z d :=
  mul_pos (capacity_pos μ (width_pos hR hd Z)) (by positivity)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem target_formula (hR : 0 < R) (hH : 0 < H) (hd : 0 < d)
    (μ : Measure E) (p Z : ℝ) :
    target μ p R H Z d = (unitVol μ / 2 * R^(dim E) * H^p) /
      ((d^Z)^(dim E) * d^p) := by
  unfold target capacity width
  rw [div_rpow hR.le (by positivity),div_rpow hH.le hd.le]
  ring

omit [BorelSpace E] in
theorem Works.next (hw : Works μ p σ b τ Z d) (hR : 0 < R) (hH : 0 < H) :
    budget μ p (width R d Z) (height H d) ≤ target μ p R H Z (2*d) := by
  have hd := zero_lt_one.trans_le hw.scale
  have hm := capacity_pos μ (width_pos hR hd Z)
  have he : capacity μ (width R (2*d) Z) = capacity μ (width R d Z) / ((2:ℝ)^Z)^(dim E) := by
    unfold capacity width
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,div_rpow hR.le (by positivity),
      div_rpow hR.le (by positivity),mul_rpow (by positivity) (by positivity)]
    ring
  have ht : (d^2)^p = (d^p)^2 := by
    rw [← rpow_natCast_mul hd.le,mul_comm, rpow_mul_natCast hd.le]
  rw [budget,target,he,height,div_rpow hH.le (by positivity),ht,
    div_rpow hH.le (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
  have h₁ := rpow_pos_of_pos hd p
  have h₂ := rpow_pos_of_pos (by positivity : 0 < (2:ℝ)^Z) (dim E)
  have h₃ := rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p
  have h₄ := rpow_pos_of_pos hH p
  field_simp
  linarith only [hw.step]

end NonLocalLib.Application.E4.Bound

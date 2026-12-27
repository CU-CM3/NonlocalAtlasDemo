module

public import NonLocalLib.Application.E1OscScheme
public import NonLocalLib.Application.E4BoundTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Working widths, the initial threshold and the limiting bound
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

omit [μ.IsAddHaarMeasure] in
theorem Scheme.den_pos (h : Scheme μ p σ A D Z) (hp : 0 < p) (i : ℕ) :
    0 < den (dim E) p Z D i := (zero_lt_one.trans_le (h.at i)).trans_le
      (den_ge dim_pos hp h.one h.power i)

omit [μ.IsAddHaarMeasure] in
theorem Scheme.gpos (h : Scheme μ p σ A D Z) (hp : 0 < p) (hR : 0 < R) (i : ℕ) :
    0 < gap μ p Z D R i := div_pos hR (h.den_pos hp i)

omit [μ.IsAddHaarMeasure] in
theorem Scheme.gle (h : Scheme μ p σ A D Z) (hp : 0 < p) (hR : 0 < R) (i : ℕ) :
    gap μ p Z D R i ≤ R/scale D i :=
  div_le_div_of_nonneg_left hR.le (zero_lt_one.trans_le (h.at i))
    (den_ge dim_pos hp h.one h.power i)

omit [Nontrivial E] in
theorem unit_pos' (μ : Measure E) [μ.IsAddHaarMeasure] (hd : 0 < D) (p Z : ℝ) :
    0 < unit μ p Z D := div_pos (half_pos (unit_pos μ)) (by positivity)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem goal_start (μ : Measure E) (hD : 0 < D) (hR : 0 < R) (hH : 0 < H) (p Z : ℝ) :
    goal μ p Z D R H 0 = unit μ p Z D * R^(dim E) * H^p := by
  have he : goal μ p Z D R H 0 = target μ p R H Z D := by
    simp [goal,target,gap,den,scale,bend,width]
  rw [he,target_formula hR hH hD,unit]
  ring

theorem Scheme.decay (h : Scheme μ p σ A D Z) (hp : 0 < p) (hR : 0 < R) (hH : 0 < H)
    (hle : ∀ i, K ≤ goal μ p Z D R H i) : K ≤ 0 := by
  refine to_zero μ hp hR h.one hH h.power (fun i => (hle i).trans ?_)
  have hd := zero_lt_one.trans_le (h.at i)
  have hw : gap μ p Z D R i ≤ width R (scale D i) Z := by
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (bend_ge dim_pos hp _)
  have h₀ := rpow_le_rpow (h.gpos hp hR i).le hw (show 0 ≤ dim E from Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (unit_pos μ).le) (by norm_num : (0:ℝ) ≤ 2))
    (rpow_nonneg (div_pos hH hd).le _)

end NonLocalLib.Application.E1.Osc

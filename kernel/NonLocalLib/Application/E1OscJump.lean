module

public import NonLocalLib.Application.E1OscLadder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Exact cancellation of geometric losses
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

def jump (N p Z : ℝ) := ((2:ℝ)^Z)^N*2^p

omit [MeasurableSpace E] [NormedSpace ℝ E] in
theorem jump_gt (hN : 0 ≤ N) (hp : 0 < p) (hZ : 1 ≤ Z) :
    1 < jump N p Z := by
  have h : 1 ≤ ((2:ℝ)^Z)^N := one_le_rpow
    (one_le_rpow one_le_two (zero_le_one.trans hZ)) hN
  exact (one_lt_rpow one_lt_two hp).trans_le (le_mul_of_one_le_left (by positivity) h)

theorem unit_jump (μ : Measure E) (hd : 0 < D) (p Z : ℝ) (i : ℕ) :
    unit μ p Z (scale D i) * (jump (dim E) p Z)^i = unit μ p Z D := by
  induction i with
  | zero => simp [scale]
  | succ i ih =>
    have he := hd.trans_le (scale_ge hd i)
    have hs : unit μ p Z (scale D (i+1)) * jump (dim E) p Z = unit μ p Z (scale D i) := by
      rw [scale_next,unit,unit,jump,mul_rpow (by norm_num) he.le,
        mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) he.le]
      field_simp
    rw [pow_succ',← mul_assoc,hs,ih]

theorem unit_cost (μ : Measure E) (hd : 0 < D) (hh : 0 < h) (p Z : ℝ) (i : ℕ) :
    unit μ p Z (scale D i) * ((jump (dim E) p Z)^i*h)^p =
      unit μ p Z D * h * ((jump (dim E) p Z)^i*h)^(p-1) := by
  have hj : 0 < jump (dim E) p Z := by unfold jump;positivity
  rw [show ((jump (dim E) p Z)^i*h)^p = (jump (dim E) p Z)^i*h *
    ((jump (dim E) p Z)^i*h)^(p-1) by
      rw [mul_comm _ (_ ^ (p-1)),← rpow_add_one (by positivity),sub_add_cancel]]
  rw [← mul_assoc,← mul_assoc,unit_jump μ hd]

end NonLocalLib.Application.E1.Osc

module

public import NonLocalLib.Application.E3ExcessAnnulus
public import NonLocalLib.Application.E3OscOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Positive test against the negative part of a solution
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]

def minus (u : E → ℝ) (x : E) := clip (-u x)

def burden (p : ℝ) (u : E → ℝ) (x : E) := minus u x ^ (p-1)

def weight (p : ℝ) (u φ : E → ℝ) := multiplier p (above u 0) φ

omit [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem burden_nn (p : ℝ) (u : E → ℝ) (x : E) :
    0 ≤ burden p u x := rpow_nonneg (nonneg _) _

omit [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weight_nn (p : ℝ) (u : E → ℝ) (hφ : ∀ x, 0 ≤ φ x) (x : E) :
    0 ≤ weight p u φ x := mul_nonneg (nonneg _) (rpow_nonneg (hφ _) _)

omit [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weight_off (hu : u x ≤ 0) (p : ℝ) (φ : E → ℝ) : weight p u φ x = 0 := by
  simp only [weight,multiplier,above,sub_zero,clip,max_eq_right hu,zero_mul]

omit [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weak_sign (hp : 1 < p) (hx : 0 < u x) (hy : u y < 0) :
    burden p u y ≤ gradient p u x y := by
  unfold burden minus gradient
  rw [PowerTest.positive hp (hy.le.trans hx.le),clip,max_eq_left (neg_nonneg.mpr hy.le)]
  exact rpow_le_rpow (neg_nonneg.mpr hy.le) (by linarith) (sub_nonneg.mpr hp.le)

omit [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem burden_off (hp : 1 < p) (hu : 0 ≤ u x) : burden p u x = 0 := by
  rw [burden,minus,clip,max_eq_right (neg_nonpos.mpr hu),zero_rpow (sub_pos.mpr hp).ne']

end NonLocalLib.Application.E2.Harnack

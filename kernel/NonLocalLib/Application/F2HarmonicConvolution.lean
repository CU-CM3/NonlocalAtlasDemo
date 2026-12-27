module

public import NonLocalLib.Application.F2HarmonicWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Preservation of the weighted class by convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
theorem weighted_smoothing (ha : 0 ≤ a) (hu : Measurable u)
    (hi : Integrable (weighted a u) μ) (hk : Continuous κ) (hc : HasCompactSupport κ) :
    Integrable (weighted a (mollify μ κ u)) μ := by
  let w := fun z : E => κ z * (1+‖z‖)^a
  have hw : Continuous w := hk.mul ((show Continuous (fun z : E => 1+‖z‖) by fun_prop).rpow_const
    (fun x => Or.inl (ne_of_gt (by positivity : (0:ℝ) < 1+‖x‖))))
  have hj : Integrable w μ := hw.integrable_of_hasCompactSupport
    (hc.mul_right (f' := fun z => (1+‖z‖)^a))
  have hp := hi.mul_prod hj.abs
  have h₀ := ((measurePreserving_sub_prod μ μ).integrable_comp
    hp.aestronglyMeasurable).mpr hp
  have h₁ : Integrable
      (fun z : E × E => (κ z.2 * u (z.1-z.2)) / (1+‖z.1‖)^a) (μ.prod μ) := by
    refine h₀.mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards with z
    change ‖_ / _‖ ≤ weighted a u (z.1-z.2) * |w z.2|
    unfold w
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+‖z.1‖)^a),
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+‖z.2‖)^a)]
    have h₂ := mul_le_mul_of_nonneg_left (weighted_move ha u z.1 z.2) (abs_nonneg (κ z.2))
    rw [mul_div_assoc]
    linarith only [h₂]
  apply h₁.integral_prod_left.abs.congr
  filter_upwards with x
  change |∫ z, κ z*u (x-z)/(1+‖x‖)^a ∂μ| = _
  rw [integral_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^a)]
  rfl

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem smooth_positive (μ : Measure E) (hk : ∀ y, 0 ≤ κ y) (hu : ∀ y, 0 ≤ u y)
    (x : E) : 0 ≤ mollify μ κ u x :=
  integral_nonneg (fun y => mul_nonneg (hk y) (hu (x-y)))

end NonLocalLib.Application.F2.Harmonic

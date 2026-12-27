module

public import NonLocalLib.Application.E4GainSlices
public import NonLocalLib.Application.E4GainExpenses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Dimensionless moments and smaller powers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem portion_big (hH : 0 < H) (hβ : 0 ≤ β) (hq : β ≤ q) (x : ℝ) :
    |x|^β ≤ H^β*(1 + portion q H x) := by
  rw [← portion_mul β x hH]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (|x| / H) 1 with h|h
  · exact (rpow_le_one (by positivity) h hβ).trans (le_add_of_nonneg_right
      (portion_nn q x hH.le))
  exact (rpow_le_rpow_of_exponent_le h hq).trans (le_add_of_nonneg_left zero_le_one)

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem standardize (hH : 0 < H)
    (h : Mass μ (fun x => |w x|^q) (C * H^q)) :
    Mass μ (fun x => portion q H (w x)) C := by
  have ht := h.scale (show 0 ≤ (H^q)⁻¹ by positivity)
  refine (ht.replace ?_).raise ?_
  · filter_upwards with x
    rw [← portion_mul q _ hH,inv_mul_cancel_left₀ (by positivity)]
  field_simp
  exact le_rfl

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem to_moment (hH : 0 < H)
    (h : Mass μ (fun x => portion q H (w x)) C) :
    Mass μ (fun x => |w x|^q) (C * H^q) := by
  rw [mul_comm]
  exact (h.scale (show 0 ≤ H^q by positivity)).replace (Eventually.of_forall
    (fun x => portion_mul q _ hH))

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem smaller_power [IsFiniteMeasure μ] (hH : 0 < H) (hβ : 0 ≤ β)
    (hq : β ≤ q) (hw : Measurable w) (h : Mass μ (fun x => portion q H (w x)) C) :
    Mass μ (fun x => |w x|^β) ((μ.real univ + C)*H^β) := by
  have hi := ((Mass.constant μ 1).add h).scale (show 0 ≤ H^β by positivity)
  refine (hi.smaller ?_ (fun _ => by positivity)
    (Eventually.of_forall (fun x => portion_big hH hβ hq (w x)))).raise (le_of_eq (by ring))
  simp only [← Real.norm_eq_abs]
  exact hw.norm.pow_const _

end NonLocalLib.Application.E4.Gain

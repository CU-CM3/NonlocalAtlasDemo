module

public import NonLocalLib.Application.E4GainSlices
public import NonLocalLib.Application.E4GainExpenses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · One-point contributions to the integrated error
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
theorem fee_finite (μ : Measure E) [μ.IsAddHaarMeasure] (hs : 0 < s) (hs' : s < 1) :
    Mass μ (fee s) (price μ 2 (2*s)) := by
  exact ⟨gain_int μ (lt_add_of_pos_right _ (by positivity)) (add_lt_add_right (by linarith) _),
    le_rfl⟩

theorem row_estimate (hs : 0 < s) (hs' : s < 1) (hH : 0 ≤ H)
    (hw : Measurable w)
    (h : Mass (μ.restrict B) (fun x => portion q H (w x)) C) :
    Mass ((μ.restrict B).prod (μ.restrict B)) (rowsFee s q H w)
      (price μ 2 (2*s)*C) := by
  have h₀ := fee_finite μ hs hs'
  apply (h.scale (price_nn' μ 2 (2*s))).slices _ (rows_nn _ _ hH _)
  · filter_upwards with x
    have hh : Mass (μ.restrict B) (fun y => fee s (x-y)) (price μ 2 (2*s)) := by
      have hi := h₀.finite.comp_sub_left x
      refine ⟨hi.restrict,(setIntegral_le_integral hi
        (Eventually.of_forall (fun y => fee_nn s (x-y)))).trans ?_⟩
      rw [integral_sub_left_eq_self]; exact h₀.bound
    refine ((hh.scale (portion_nn q (w x) hH)).replace
      (Eventually.of_forall (fun y => mul_comm _ _))).raise (mul_comm _ _).le
  unfold rowsFee portion
  simp only [← Real.norm_eq_abs]
  exact ((fee_meas s).comp (measurable_fst.sub measurable_snd)).mul
    (((hw.comp measurable_fst).norm.div_const _).pow_const _)

end NonLocalLib.Application.E4.Gain

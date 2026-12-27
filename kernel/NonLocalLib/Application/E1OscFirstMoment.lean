module

public import NonLocalLib.Application.E1OscJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Interpolating the p-th moment using the first moment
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

variable {θ α : ℝ}

def firstMean (μ : Measure E) (u : E → ℝ) (o : E) (r : ℝ) :=
  (∫ x in ball o r, |u x| ∂μ) / μ.real (ball o r)

omit [BorelSpace E] [Nontrivial E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem first_nn (μ : Measure E) (u : E → ℝ) (o : E) (r : ℝ) :
    0 ≤ firstMean μ u o r :=
  div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) ENNReal.toReal_nonneg

theorem interpolate (hp : 1 < p) (hR : 0 < R) (hr : r ≤ R) (ht : 0 ≤ H)
    (hu : Space (μ.restrict (ball o R)) p a u)
    (h : ∀ᵐ x ∂μ.restrict (ball o r), |u x| ≤ H) :
    (∫ x in ball o r, |u x|^p ∂μ) ≤ H^(p-1) * (unitVol μ * R^(dim E) * firstMean μ u o R) := by
  let _ := finite_ball μ o R
  have hi := (space_integrable hu hp).abs
  have hin : ball o r ⊆ ball o R := ball_subset_ball hr
  have hv := unit_pos μ
  have hn : 0 ≤ H^(p-1) := rpow_nonneg ht _
  have he : unitVol μ * R^(dim E) * firstMean μ u o R =
      (∫ x in ball o R, |u x| ∂μ) := by
    rw [firstMean,volume_formula μ o hR,mul_div_cancel₀ _ (by positivity)]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall hin)) hn)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (pth_nn _ _))
    ((hi.mono_measure (Measure.restrict_mono hin le_rfl)).const_mul _) ?_
  filter_upwards [h] with x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (abs_nonneg _) hx (sub_nonneg.mpr hp.le)) (abs_nonneg _))
  rw [← rpow_add_one' (abs_nonneg _) (by linarith : p-1+1 ≠ 0),sub_add_cancel]

end NonLocalLib.Application.E1.Osc

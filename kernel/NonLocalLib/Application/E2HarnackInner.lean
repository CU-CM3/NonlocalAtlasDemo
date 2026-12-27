module

public import NonLocalLib.Application.E2HarnackSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Control the lower level on the three-quarter ball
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
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem three_quarters (hp : 1 < p) (hh : 0 < h) (hR : 0 < R) (hc : Ramp o R (R/8) φ)
    (hu : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h)
    (hw : Integrable (multiplier p (above u 0) φ) (μ.restrict (ball o R))) :
    moment μ (ball o ((3/4)*R)) p 0 u ≤
      h^(p-1) * (∫ x in ball o R, multiplier p (above u 0) φ x ∂μ) := by
  let w := multiplier p (above u 0) φ
  have hi : ball o ((3/4)*R) ⊆ ball o R := ball_subset_ball (by linarith)
  have hn (x : E) : 0 ≤ w x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hm : μ.restrict (ball o ((3/4)*R)) ≤ μ.restrict (ball o R) := Measure.restrict_mono hi le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hw
    (Eventually.of_forall hn) (Eventually.of_forall hi)) (rpow_nonneg hh.le _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (trunc_pos _ _ _))
    ((hw.mono_measure hm).const_mul _)
  filter_upwards [ae_mono hm hu,ae_restrict_mem measurableSet_ball] with x hx hx'
  have h₀ : clip (u x-0) ≤ h := by simpa [clip] using max_le hx hh.le
  have h₁ := rpow_le_rpow (nonneg _) h₀ (sub_nonneg.mpr hp.le)
  have h₂ := hc.inner x (by rwa [show R-2*(R/8) = (3/4)*R by ring])
  change clip (u x-0)^p ≤ h^(p-1) * (clip (u x-0) * φ x^p)
  rw [h₂,Real.one_rpow,mul_one,split_power hp (nonneg _)]
  exact mul_le_mul_of_nonneg_right h₁ (nonneg _)

end NonLocalLib.Application.E2.Harnack

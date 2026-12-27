module

public import NonLocalLib.Application.E1OscVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Bounds at a known height and on a smaller ball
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

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem mult_le (hp : 0 < p) (hh : 0 < h) (hc : Ramp o r g φ) (hu : u x ≤ h) :
    multiplier p (above u 0) φ x ≤ h := by
  refine (mul_le_of_le_one_right (nonneg _) (rpow_le_one (hc.pos _) (hc.top _) hp.le)).trans ?_
  simp only [above,clip,sub_zero]
  exact max_le hu hh.le

theorem height_bound (hw : ∀ x, 0 ≤ w x) (hR : 0 < R)
    (hl : ∀ᵐ x ∂μ.restrict (ball o R), w x ≤ h) :
    (∫ x in ball o R, w x ∂μ) ≤ unitVol μ * R^(dim E) * h := by
  let _ := finite_ball μ o R
  refine (integral_mono_of_nonneg (Eventually.of_forall hw)
    (integrable_const (μ := μ.restrict (ball o R)) h) hl).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,volume_formula μ o hR]

omit [Nontrivial E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem on_inner (hp : 1 < p) (hh : 0 < h) (hR : 0 < R) (hc : Ramp o R (R/4) φ)
    (hu : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h)
    (hw : Integrable (multiplier p (above u 0) φ) (μ.restrict (ball o R))) :
    moment μ (ball o (R/2)) p 0 u ≤
      h^(p-1) * (∫ x in ball o R, multiplier p (above u 0) φ x ∂μ) := by
  let w := multiplier p (above u 0) φ
  have hi : ball o (R/2) ⊆ ball o R := ball_subset_ball (by linarith)
  have hn (x : E) : 0 ≤ w x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hm : μ.restrict (ball o (R/2)) ≤ μ.restrict (ball o R) := Measure.restrict_mono hi le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hw
    (Eventually.of_forall hn) (Eventually.of_forall hi)) (rpow_nonneg hh.le _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (trunc_pos _ _ _))
    ((hw.mono_measure hm).const_mul _)
  filter_upwards [ae_mono hm hu,ae_restrict_mem measurableSet_ball] with x hx hx'
  have h₀ : clip (u x-0) ≤ h := by simpa [clip] using max_le hx hh.le
  have h₁ := rpow_le_rpow (nonneg _) h₀ (sub_nonneg.mpr hp.le)
  have h₂ := hc.inner x (by rwa [show R-2*(R/4) = R/2 by ring])
  change clip (u x-0)^p ≤ h^(p-1) * (clip (u x-0) * φ x^p)
  rw [h₂,Real.one_rpow,mul_one,split_power hp (nonneg _)]
  exact mul_le_mul_of_nonneg_right h₁ (nonneg _)

theorem moment_top (hp : 0 < p) (hh : 0 < h) (hR : 0 < R)
    (hu : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h) :
    moment μ (ball o R) p 0 u ≤ unitVol μ * R^(dim E) * h^p := by
  apply height_bound (trunc_pos p 0 u) hR
  filter_upwards [hu] with x hx
  exact rpow_le_rpow (nonneg _) (show clip (u x-0) ≤ h by simpa [clip] using max_le hx hh.le) hp.le

end NonLocalLib.Application.E1.Osc

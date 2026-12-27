module

public import NonLocalLib.Application.E1OscVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Controlling the source uniformly for all q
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

theorem load_size (hR : 0 < R) (hh : 0 < h) (hU : 0 < U)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hdata : R^(σ-N*b)*F ≤ h^(p-1)) :
    R^σ*(F*(U*R^N)^(1-b)*h) ≤ (1+U)*R^N*h^p := by
  have h₀ : U^(1-b) ≤ 1+U := by
    rcases le_total U 1 with he|he
    · exact (rpow_le_one hU.le he (sub_nonneg.mpr hb')).trans (le_add_of_nonneg_right hU.le)
    exact (show U^(1-b) ≤ U by simpa using rpow_le_rpow_of_exponent_le he (sub_le_self (1:ℝ) hb)).trans (le_add_of_nonneg_left zero_le_one)
  have h₁ := mul_le_mul hdata h₀ (rpow_nonneg hU.le _) (rpow_nonneg hh.le _)
  rw [rpow_sub hR] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ R^N*h by positivity)
  rw [mul_rpow hU.le (by positivity),← rpow_mul hR.le,show N*(1-b) = N-N*b by ring,
    rpow_sub hR]
  refine le_trans (le_of_eq ?_) (h₂.trans_eq ?_)
  · ring
  rw [rpow_sub_one hh.ne']
  field_simp

theorem force_bound (hR : 0 < R) (hh : 0 < h) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : R^(σ-dim E*b)*F ≤ h^(p-1))
    (hw : ∀ x, 0 ≤ w x) (hle : ∀ᵐ x ∂μ.restrict (ball o R), w x ≤ h) :
    R^σ * (∫ x in ball o R, |f x| * w x ∂μ) ≤ (1+unitVol μ)*R^(dim E)*h^p := by
  have h₀ := hf.estimate univ
  rw [setIntegral_univ,measureReal_restrict_apply_univ,volume_formula μ o hR] at h₀
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hR.le σ))
    (load_size hR hh (unit_pos μ) hb hb' hF)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ hh.le)
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg
    (Eventually.of_forall (fun x => mul_nonneg (abs_nonneg _) (hw x))) (hf.finite.abs.mul_const _)
  exact hle.mono fun x hx => mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end NonLocalLib.Application.E1.Osc

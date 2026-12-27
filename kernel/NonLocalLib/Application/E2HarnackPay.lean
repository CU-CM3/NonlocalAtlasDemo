module

public import NonLocalLib.Application.E2HarnackSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Cancellation of the radius-dependent iteration constant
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
omit [BorelSpace E] in
theorem pay (hd : 0 < D) (hr : 0 < r) (hr' : r ≤ t)
    (hG : 1 < G) (hg : jump (dim E) p Z ≤ G^(p-1))
    (hP : 1 ≤ P) (hk : G*2^(dim E) ≤ unit μ p Z D*P^(p-1)) (hH : 0 < H) (i : ℕ) :
    G^(i+1)*(P*H) * ((2*r)^(dim E) * H^(p-1)) ≤
      unit μ p Z (scale D i) * t^(dim E) * (G^i*(P*H))^p := by
  have hG' := zero_lt_one.trans hG
  have hP' := zero_lt_one.trans_le hP
  have ht := hr.trans_le hr'
  have hx := unit_pos' μ (hd.trans_le (scale_ge hd i)) p Z
  have hj := power_step hG hg hP hH i
  have h₀ := mul_le_mul_of_nonneg_left hj hx.le
  rw [← mul_assoc,← mul_assoc,unit_jump μ hd] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right hk (rpow_nonneg hH.le (p-1))).trans h₀
  have h₂ := mul_le_mul (rpow_le_rpow hr.le hr' (dim_pos (E := E)).le) h₁
    (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ G^i*(P*H) by positivity)
  have he : (G^i*(P*H))^p = (G^i*(P*H))^(p-1) * (G^i*(P*H)) := by
    rw [← rpow_add_one (by positivity),sub_add_cancel]
  rw [he,pow_succ,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  linarith only [h₃]

omit [Nontrivial E] [BorelSpace E] in
theorem interpolate_pm (hp : 1 < p) (ht : t ≤ R) (hH : 0 < H)
    (hu : Space (μ.restrict (ball o R)) p a u)
    (hh : ∀ᵐ x ∂μ.restrict (ball o t), |u x| ≤ H) :
    (∫ x in ball o t, |u x|^p ∂μ) ≤ H * ∫ x in ball o R, |u x|^(p-1) ∂μ := by
  have hj := moment_int hu (sub_pos.mpr hp) (by linarith)
  have hs : ball o t ⊆ ball o R := ball_subset_ball ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hj
    (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall hs)) hH.le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg _) _)
    ((hj.mono_measure (Measure.restrict_mono hs le_rfl)).const_mul _) ?_
  filter_upwards [hh] with x hx
  exact (split_power hp (abs_nonneg (u x))).le.trans (by
    rw [mul_comm];exact mul_le_mul_of_nonneg_right hx (by positivity))

end NonLocalLib.Application.E2.Harnack

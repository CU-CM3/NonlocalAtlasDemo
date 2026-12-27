module

public import NonLocalLib.Application.E1OscFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Moving the center inside an interior ball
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

omit [MeasurableSpace E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem enclosed (hx : x ∈ ball o (R-g)) : closedBall x g ⊆ ball o R := by
  intro y hy
  rw [mem_ball] at hx ⊢
  rw [mem_closedBall] at hy
  linarith only [hx,hy,dist_triangle y x o]

theorem nearby_tail (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hg : 0 < g)
    (hx : x ∈ ball o (R-g)) (hM : 0 ≤ M) (ht : ∀ᵐ y ∂μ.restrict (ball o R), |u y| ≤ M)
    (hgain : Integrable (gain p (dim E+σ)) μ) (hu : Remote μ p (dim E+σ) u) :
    outside μ p σ u x g ≤ M^(p-1)*(g^(-σ)*price μ p σ) +
      (2*(R/g))^(dim E+σ) * outside μ p σ u o R := by
  let S := (ball o R)ᶜ
  let J := S.indicator (far p (dim E+σ) u o)
  let L := (2*(R/g))^(dim E+σ)
  have hS : MeasurableSet S := measurableSet_ball.compl
  have hle : g < R := sub_pos.mp (dist_nonneg.trans_lt (mem_ball.mp hx))
  have hR := hg.trans hle
  have hd := (one_le_div hg).mpr hle.le
  have hb := enclosed hx
  have hi : ball x g ⊆ ball o R := ball_subset_closedBall.trans hb
  have hx' := hi (mem_ball_self hg)
  have h₁ : closedBall x (R/(R/g)) ⊆ ball o R := by rwa [div_div_cancel₀ hR.ne']
  have hj : Integrable J μ := (integrable_indicator_iff hS).mpr (hu o R hR)
  obtain ⟨h₂,h₃⟩ := shell_estimate hg hgain x
  have h₀ : ∀ᵐ y ∂μ, far p (dim E+σ) u x y ≤
      M^(p-1)*shell (dim E+σ) x y + L*J y := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp ht] with y hy
    by_cases h : y ∈ ball o R
    · rw [show J y = 0 from indicator_of_notMem (show y ∉ S from fun h' => h' h) _,
        mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (hy h)
        (sub_nonneg.mpr hp.le)) (rad_nn _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (rad_nn _ _)))
    unfold J;rw [indicator_of_mem (show y ∈ S from h),far,far,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (separated hd hR le_rfl ha hx' h h₁) (by positivity)
  have h₄ : (∫ y in (ball x g)ᶜ, J y ∂μ) = outside μ p σ u o R := by
    unfold J
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr
      (compl_subset_compl.mpr hi)]
    rfl
  have h₅ := h₂.const_mul (M^(p-1))
  have h₆ := (hj.restrict (s := (ball x g)ᶜ)).const_mul L
  refine (integral_mono_of_nonneg (Eventually.of_forall (far_nn _ _ _ _))
    (h₅.add h₆) (ae_restrict_of_ae h₀)).trans ?_
  rw [Pi.add_def,integral_add h₅ h₆,integral_const_mul,integral_const_mul,h₄]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity)) le_rfl

end NonLocalLib.Application.E1.Osc

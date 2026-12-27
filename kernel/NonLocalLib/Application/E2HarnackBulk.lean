module

public import NonLocalLib.Application.E2HarnackInside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Integrating the opposite-sign moment on the ball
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

omit [Nontrivial E] [BorelSpace E] in
theorem burden_integrable (hp : 1 < p)
    (hu : Space (μ.restrict (ball o R)) p a u) :
    Integrable (burden p u) (μ.restrict (ball o R)) := by
  have hm := hu.measurable
  refine (moment_int hu (sub_pos.mpr hp) (by linarith)).mono_nonneg
    (show Measurable (burden p u) by unfold burden minus clip;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (burden_nn _ _)) ?_
  exact Eventually.of_forall (fun x => rpow_le_rpow (nonneg _)
    (max_le (neg_le_abs (u x)) (abs_nonneg _)) (sub_nonneg.mpr hp.le))

omit [Nontrivial E] in
theorem inside (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hg : 0 < g)
    (hc : Ramp o R g φ) (hu : Space (μ.restrict (ball o R)) p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ)
    (hL : 0 ≤ L) (hK : Elliptic μ (dim E+σ) L K₀)
    (hw : Integrable (weight p u φ) (μ.restrict (ball o R)))
    (hi : Integrable (test K₀ (gradient p u) (weight p u φ))
      ((μ.restrict (ball o R)).prod (μ.restrict (ball o R)))) :
    let ν := μ.restrict (ball o R)
    let w := weight p u φ
    (2*R)^(-(dim E+σ)) * ((∫ x, w x ∂ν)*(∫ y, burden p u y ∂ν)) ≤
      2*(∫ z, test K₀ (gradient p u) w z ∂ν.prod ν) +
        L*debt μ p σ g*moment μ (ball o R) p 0 u := by
  let ν := μ.restrict (ball o R)
  have hm : ∀ᵐ z : E × E ∂ν.prod ν, z ∈ ball o R ×ˢ ball o R := by
    unfold ν
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  obtain ⟨hj,he⟩ := cutoff_error (zero_lt_one.trans hp) le_rfl le_rfl hg zero_le_one
    (by simpa using hc.control) hc.cut.meas hu hgain
  rw [Real.one_rpow,one_mul] at he
  have hj' := hj.const_mul (L * constant p)
  have hi' := hi.const_mul (2:ℝ)
  have h₁ := (hw.mul_prod (burden_integrable hp hu)).const_mul ((2*R)^(-(dim E+σ)))
  have h := integral_mono_ae h₁ (hi'.add hj') (by
    filter_upwards [hm,restricted_kernel (ball o R) (ball o R) hK] with z hz hk
    exact inner_credit hp ha hL hz.1 hz.2 hc.pos hk u)
  rw [integral_const_mul,integral_prod_mul,Pi.add_def,integral_add hi' hj',
    integral_const_mul,integral_const_mul] at h
  have h₀ : 0 ≤ constant p := by unfold constant;positivity
  refine h.trans (add_le_add le_rfl ?_)
  unfold debt
  rw [← mul_assoc L (constant p),mul_assoc (L * constant p)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hL h₀)

end NonLocalLib.Application.E2.Harnack

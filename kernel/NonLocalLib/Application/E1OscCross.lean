module

public import NonLocalLib.Application.E1OscOutside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Integrating the exterior lower bound on a measurable set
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

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem space_integrable {ν : Measure E} [IsFiniteMeasure ν]
    (hu : Space ν p a u) (hp : 1 < p) : Integrable u ν := by
  apply ((integrable_const (1:ℝ)).add hu.finite).mono' hu.measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.add_apply]
  rcases le_total |u x| 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  exact (show |u x| ≤ |u x|^p by simpa using rpow_le_rpow_of_exponent_le h hp.le).trans
    (le_add_of_nonneg_left zero_le_one)

theorem cross_measure (hp : 1 < p) (ht : 0 ≤ t)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (hr' : R/2 ≤ r)
    (hc : Ramp o r (R/d) φ)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (ha : 0 ≤ dim E+σ) (hV : 0 < V) (hm : MeasurableSet S) (hS : S ⊆ (ball o r)ᶜ)
    (hs : S ⊆ ball o (2*R)) (hlow : ∀ y ∈ S, u y ≤ -V)
    (hw : Integrable (multiplier p (above u t) φ) (μ.restrict (ball o r)))
    (hi : Integrable (crossing K₀ (gradient p u) (multiplier p (above u t) φ))
      ((μ.restrict (ball o r)).prod (μ.restrict (ball o r)ᶜ))) :
    let ν := μ.restrict (ball o r)
    let τ := μ.restrict (ball o r)ᶜ
    let w := multiplier p (above u t) φ
    credit p (dim E+σ) R V * ((∫ x, w x ∂ν) * μ.real S) ≤
      (∫ z, crossing K₀ (gradient p u) w z ∂ν.prod τ) +
      loss (dim E+σ) L d * ((∫ x, w x ∂ν) * outer μ p σ u o r) := by
  let a := dim E+σ
  let ν := μ.restrict (ball o r)
  let τ := μ.restrict (ball o r)ᶜ
  let w := multiplier p (above u t) φ
  let J := side p a u o
  let W : E → ℝ := S.indicator (fun _ => 1)
  have hm' : IsFiniteMeasure (τ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (Measure.restrict_le_self (μ := μ) (s := (ball o r)ᶜ) S).trans_lt
      ((measure_mono (μ := μ) hs).trans_lt measure_ball_lt_top)
    ⟩
  have hW : Integrable W τ := (integrable_indicator_iff hm).mpr (integrable_const _)
  have he : (∫ y, W y ∂τ) = μ.real S := by
    unfold W τ
    rw [integral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr hS,
      setIntegral_const,smul_eq_mul,mul_one]
  have hj := side_integrable hp hu.measurable hu.tail o ((half_pos hR).trans_le hr')
  have h₁ := (hw.mul_prod hW).const_mul (credit p a R V)
  have h₂ := (hw.mul_prod hj).const_mul (loss a L d)
  have hmem : ∀ᵐ z : E × E ∂ν.prod τ, z ∈ ball o r ×ˢ (ball o r)ᶜ := by
    unfold ν τ;rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)
  have hL := zero_le_one.trans hu.contrast
  have hd' := zero_lt_one.trans_le hd
  have h : (∫ z : E × E, credit p a R V * (w z.1 * W z.2) ∂ν.prod τ) ≤
      ∫ z : E × E, crossing K₀ (gradient p u) w z +
        loss a L d * (w z.1 * J z.2) ∂ν.prod τ := by
    apply integral_mono_ae h₁ (hi.add h₂)
    filter_upwards [hmem,symmetric_pair (ball o r) (ball o r)ᶜ hu.elliptic] with z hz hK
    change credit p a R V * (w z.1 * W z.2) ≤ crossing K₀ (gradient p u) w z +
      loss a L d * (w z.1 * J z.2)
    by_cases hy : z.2 ∈ S
    · rw [show W z.2 = 1 from indicator_of_mem hy _,mul_one]
      refine (favorable hp ha ht hr hc hz.1 hz.2 hK hV (hs hy) (hlow _ hy)).trans
        (le_add_of_nonneg_right ?_)
      exact mul_nonneg (by unfold loss;positivity) (mul_nonneg
        (mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)) (side_nn _ _ _ _ _))
    rw [show W z.2 = 0 from indicator_of_notMem hy _,mul_zero,mul_zero]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (adverse hp ha ht hd hR hr hc hz.1 hz.2 hL hK u)
  rw [integral_const_mul,integral_prod_mul,he,integral_add hi h₂,
    integral_const_mul,integral_prod_mul] at h
  exact h

end NonLocalLib.Application.E1.Osc

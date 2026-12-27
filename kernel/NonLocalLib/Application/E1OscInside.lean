module

public import NonLocalLib.Application.E1OscSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Local energy with two-sided measurable kernel bounds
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

omit [BorelSpace E] in
theorem restricted_kernel (B S : Set E) (hK : Elliptic μ a L K₀) :
    ∀ᵐ z : E × E ∂(μ.restrict B).prod (μ.restrict S),
      shell a z.1 z.2 ≤ K₀ z.1 z.2 ∧ K₀ z.1 z.2 ≤ L * shell a z.1 z.2 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_of_ae hK

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compare_pair (hp : 1 < p) (hφ : ∀ x, 0 ≤ φ x) (t : ℝ) (u : E → ℝ) (z : E × E)
    (hk : shell a z.1 z.2 ≤ K₀ z.1 z.2 ∧ K₀ z.1 z.2 ≤ L * shell a z.1 z.2) :
    density p a (product (above u t) φ) z ≤
      2^p * (2 * test K₀ (gradient p u) (multiplier p (above u t) φ) z +
        L * constant p * residual p a (above u t) φ z) := by
  rcases z with ⟨x,y⟩
  change radial a (x-y) ≤ K₀ x y ∧ K₀ x y ≤ L * radial a (x-y) at hk
  have hn := (rad_nn a (x-y)).trans hk.1
  have h₁ := mul_le_mul_of_nonneg_left (PowerTest.clipped hp (u x-t) (u y-t) (hφ x) (hφ y)) hn
  have h₂ := mul_le_mul_of_nonneg_left (max_clip p (u x-t) (u y-t))
    (show 0 ≤ (2:ℝ)^p * constant p * K₀ x y * |φ x-φ y|^p by unfold constant;positivity)
  have h₃ := mul_le_mul_of_nonneg_right hk.1
    (show 0 ≤ |clip (u x-t)*φ x-clip (u y-t)*φ y|^p by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hk.2
    (show 0 ≤ (2:ℝ)^p * constant p * (clip (u x-t)^p+clip (u y-t)^p) * |φ x-φ y|^p by
      have := nonneg (u x-t); have := nonneg (u y-t); unfold constant;positivity)
  simp only [density,product,above,test,gradient,multiplier,
    E12Energy.residual,flux,sub_sub_sub_cancel_right] at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem inside_bound (hp : 1 < p) (hk : 0 ≤ k) (ht : k ≤ t) (hg : 0 < g)
    (hc : Ramp o r g φ) (hu : Space (μ.restrict (ball o r)) p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ)
    (hL : 0 ≤ L) (hK : Elliptic μ (dim E+σ) L K₀)
    (hi : Integrable (test K₀ (gradient p u) (multiplier p (above u t) φ))
      ((μ.restrict (ball o r)).prod (μ.restrict (ball o r)))) :
    let ν := μ.restrict (ball o r)
    let v := product (above u t) φ
    let w := multiplier p (above u t) φ
    amount ν p σ v ≤ 2^p * (2 * (∫ z, test K₀ (gradient p u) w z ∂ν.prod ν) +
      L * debt μ p σ g * moment μ (ball o r) p k u) := by
  have hp' := zero_lt_one.trans hp
  have hv := (test_space hp (hk.trans ht) hg hc hu hgain).1
  obtain ⟨hj,he⟩ := cutoff_error hp' hk ht hg zero_le_one
    (by simpa using hc.control) hc.cut.meas hu hgain
  rw [Real.one_rpow,one_mul] at he
  have hj' := hj.const_mul (L * constant p)
  have hi' := hi.const_mul (2:ℝ)
  have hK' := restricted_kernel (ball o r) (ball o r) hK
  have h := integral_mono_ae hv.seminorm ((hi'.add hj').const_mul ((2:ℝ)^p))
    (hK'.mono (fun z hz => compare_pair hp hc.pos t u z hz))
  rw [integral_const_mul, Pi.add_def, integral_add hi' hj',integral_const_mul,
    integral_const_mul] at h
  have h₀ : 0 ≤ constant p := by unfold constant; positivity
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  unfold debt
  rw [← mul_assoc L (constant p),mul_assoc (L * constant p)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hL h₀)

#print axioms inside_bound

end NonLocalLib.Application.E1.Osc

module

public import NonLocalLib.Application.E2HarnackSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Retain the interaction of opposite signs inside the ball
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [NormedSpace ℝ E]

theorem inner_credit (hp : 1 < p) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hx : x ∈ ball o R) (hy : y ∈ ball o R) (hφ : ∀ x, 0 ≤ φ x)
    (hK : shell a x y ≤ K₀ x y ∧ K₀ x y ≤ L*shell a x y) (u : E → ℝ) :
    (2*R)^(-a) * (weight p u φ x * burden p u y) ≤
      2*test K₀ (gradient p u) (weight p u φ) (x,y) +
        L*constant p*E12Energy.residual p a (above u 0) φ (x,y) := by
  have h₀ : 0 ≤ 2*test K₀ (gradient p u) (weight p u φ) (x,y) +
        L*constant p*E12Energy.residual p a (above u 0) φ (x,y) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (2:ℝ)^p)
    exact le_trans (mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _))
      (compare_pair hp hφ 0 u (x,y) hK)
  rcases le_or_gt (u x) 0 with h|h
  · simpa only [weight_off h,zero_mul,mul_zero] using h₀
  rcases le_or_gt 0 (u y) with h'|h'
  · simpa only [burden_off hp h',mul_zero] using h₀
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rintro rfl;exact (lt_asymm h h')))
  have he : ‖x-y‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y o]
  have hk := (rpow_le_rpow_of_nonpos hd he (neg_nonpos.mpr ha)).trans hK.1
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul hk (weak_sign hp h h') (burden_nn _ _ _) ((rad_nn _ _).trans hK.1))
    (weight_nn p u hφ x)
  have hn : 0 ≤ L*constant p*E12Energy.residual p a (above u 0) φ (x,y) := by
    refine mul_nonneg (mul_nonneg hL (by unfold constant;positivity)) ?_
    exact mul_nonneg (mul_nonneg (rad_nn _ _) (add_nonneg
      (rpow_nonneg (nonneg _) _) (rpow_nonneg (nonneg _) _))) (rpow_nonneg (abs_nonneg _) _)
  have hj : 0 ≤ (2*R)^(-a) * (weight p u φ x * burden p u y) :=
    mul_nonneg (rpow_nonneg (by linarith [norm_nonneg (x-y)]) _)
      (mul_nonneg (weight_nn p u hφ x) (burden_nn _ _ _))
  simp only [test,weight_off h'.le,sub_zero]
  linarith only [hh,hn,hj]

end NonLocalLib.Application.E2.Harnack

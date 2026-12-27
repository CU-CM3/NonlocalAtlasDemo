module

public import NonLocalLib.Application.E3ExcessTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Translate the absolute exterior moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

omit [Nontrivial E] in
theorem shift_outside (hp : 1 < p) (hR : 0 < R)
    (ht : Remote μ p (dim E+σ) u) (hg : Integrable (gain p (dim E+σ)) μ)
    (hc : |c| ≤ 2*H) :
    outside μ p σ (delta u c) o R ≤ (2:ℝ)^(p-1)*
      (outside μ p σ u o R + (R^(-σ)*price μ p σ)*(2*H)^(p-1)) := by
  have hH := (abs_nonneg c).trans hc
  obtain ⟨hi,h⟩ := shell_estimate hR hg o
  have hj := ((ht o R hR).add (hi.mul_const ((2*H)^(p-1)))).const_mul ((2:ℝ)^(p-1))
  refine (integral_mono_of_nonneg (Eventually.of_forall (far_nn _ _ _ _)) hj ?_).trans ?_
  · filter_upwards with y
    refine (mul_le_mul_of_nonneg_left (translated_bound (sub_nonneg.mpr hp.le) hc (u y))
      (rad_nn (dim E+σ) (o-y))).trans_eq ?_
    simp only [Pi.add_apply,far,shell]
    ring
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (ht o R hR) (hi.mul_const _),integral_mul_const]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)

omit [Nontrivial E] in
theorem Control.tail_shift (h : Control μ p σ u o R H) (hp : 1 < p)
    (hR : 0 < R) (hH : 0 < H) (ht : Remote μ p (dim E+σ) u)
    (hg : Integrable (gain p (dim E+σ)) μ)
    (hK : 0 < K) (hk : Price μ p σ K) (hc : |c| ≤ 2*H) :
    R^σ * outside μ p σ (delta u c) o R ≤ (K*H)^(p-1) := by
  refine (mul_le_mul_of_nonneg_left (shift_outside hp hR ht hg hc) (by positivity)).trans ?_
  rw [mul_left_comm,mul_add (R^σ),← mul_assoc (R^σ),← mul_assoc (R^σ),
    rpow_neg hR.le,mul_inv_cancel₀ (by positivity),one_mul,
    mul_rpow (by norm_num : (0:ℝ) ≤ 2) hH.le,mul_rpow hK.le hH.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add h.distant (le_refl _)) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hk.2 (by positivity))

end NonLocalLib.Application.E3.Excess

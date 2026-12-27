module

public import NonLocalLib.Application.E1OscCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Tail contribution at moving levels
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

def cost (μ : Measure E) (p σ L T : ℝ) :=
  2^p * (2 * loss (dim E+σ) L 1 * T + L * bulkCoeff μ p σ)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem cost_nn (μ : Measure E) (hp : 0 < p) (σ : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T₀) :
    0 ≤ cost μ p σ L T₀ :=
  mul_nonneg (by positivity) (add_nonneg (by unfold loss; positivity)
    (mul_nonneg hL (bulk_nn μ p σ hp)))

omit [BorelSpace E] in
theorem w_integral (hp : 1 < p) (hk : 0 ≤ k) (ht : 0 < t-k)
    (hc : Ramp o r g φ) (hu : Space (μ.restrict (ball o r)) p a u)
    (hw : Space (μ.restrict (ball o r)) p a (multiplier p (above u t) φ)) :
    (∫ x in ball o r, multiplier p (above u t) φ x ∂μ) ≤ (t-k)^(-(p-1))*moment μ (ball o r) p k u := by
  let _ := finite_ball μ o r
  rw [moment,← integral_const_mul]
  exact integral_mono (space_integrable hw hp)
    ((trunc_finite (zero_lt_one.trans hp) hk hu).const_mul _) (barrier_weight hp ht hc u)

theorem fit_loss (hL : 0 ≤ L) (hd : 0 < d) (hH : 0 < H) (hR : 0 < R)
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hJ : W ≤ (H/d)^(-(p-1)) * Y)
    (h : R^σ * G ≤ T₀*H^(p-1)) (N : ℝ) :
    loss (N+σ) L d * W * G ≤ loss (N+σ) L 1 * T₀ * d^(stretch N p σ) * R^(-σ) * Y := by
  have hn : G ≤ (T₀*H^(p-1))/R^σ := (le_div_iff₀' (by positivity)).mpr h
  have h₀ := mul_le_mul hJ hn hG (hW.trans hJ)
  have hl : 0 ≤ loss (N+σ) L d := by unfold loss;positivity
  rw [mul_assoc (loss _ _ _) W]
  refine (mul_le_mul_of_nonneg_left h₀ hl).trans_eq ?_
  unfold loss stretch
  rw [mul_one,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,
    div_rpow hH.le hd.le,rpow_add hd (N+σ) (p-1),
    rpow_neg hH.le,rpow_neg hd.le,rpow_neg hR.le]
  field_simp

end NonLocalLib.Application.E1.Osc

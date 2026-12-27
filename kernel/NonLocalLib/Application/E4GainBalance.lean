module

public import NonLocalLib.Application.E4GainGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Multiplication by a squared cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open E3.Excess

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
theorem aligned (hm : 1 ≤ m) (hβ : 1 ≤ β) (he : a-b = v-w) :
    (pressure m a-pressure m b)*(pressure β v-pressure β w) =
      |pressure m a-pressure m b| * |pressure β v-pressure β w| := by
  rw [← abs_mul]
  symm
  apply abs_of_nonneg
  have hf := (pressure_strict (zero_lt_one.trans_le hm)).monotone
  have hg := (pressure_strict (zero_lt_one.trans_le hβ)).monotone
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h))
      (sub_nonpos.mpr (hg (by linarith)))
  exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg (by linarith)))

theorem tilted (hβ : 1 ≤ β) (h : F*(pressure β v-pressure β w) =
      |F| * |pressure β v-pressure β w|) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |F| * |pressure β v-pressure β w| * size x y^2 -
      2*|F| * size v w^β*size x y*|x-y| ≤ F*(pressure β v*x^2-pressure β w*y^2) := by
  have h₀ := zero_lt_one.trans_le hβ
  have h₁ : |x^2-y^2| ≤ |x-y| * (2*size x y) := by
    rw [sq_sub_sq,abs_mul,mul_comm |x+y|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [two_mul]
    exact (abs_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have h₂ (t : ℝ) (ht : |t| ≤ size v w) :
      |F*pressure β t*(x^2-y^2)| ≤ 2*|F| * size v w^β*size x y*|x-y| := by
    rw [abs_mul,abs_mul,ImplicitFlow.magnitude h₀]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) ht h₀.le) (abs_nonneg F)) h₁
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (rpow_nonneg (size_nn _ _) _))).trans_eq ?_
    ring
  simp only [← h,size,abs_of_nonneg hx,abs_of_nonneg hy]
  rcases le_total x y with hxy|hxy
  · have he := (abs_le.mp (h₂ v (le_max_left _ _))).1
    rw [max_eq_right hxy]
    unfold size at he
    rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_right hxy] at he
    linarith only [he]
  have he := (abs_le.mp (h₂ w (le_max_right _ _))).1
  rw [max_eq_left hxy]
  unfold size at he
  rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_left hxy] at he
  linarith only [he]

end NonLocalLib.Application.E4.Gain

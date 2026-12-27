module

public import NonLocalLib.Application.E3MeasureSeparation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A quantitative bound on good pairs of points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def increment (p b β a d x y : ℝ) :=
  (pressure (p-1) a-pressure (p-1) d)*(response b β x-response b β y)

theorem increment_nn (hp : 1 < p) (hb : 0 < b) (hβ : 0 < β) (he : a-d = x-y) :
    0 ≤ increment p b β a d x y := by
  have h := (pressure_strict (sub_pos.mpr hp)).monotone
  rcases le_total a d with h'|h'
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h h'))
      (sub_nonpos.mpr (response_bounds hb hβ (by linarith)).1)
  exact mul_nonneg (sub_nonneg.mpr (h h'))
    (sub_nonneg.mpr (response_bounds hb hβ (by linarith)).1)

theorem increment_flip (p b β a d x y : ℝ) :
    increment p b β (-a) (-d) (-x) (-y) = increment p b β a d x y := by
  simp only [increment,pressure,neg_neg,response_odd]
  ring

def signal (p b β k t : ℝ) := k*t^(p-1)*((2^β-1)*(b/t)^β)

theorem signal_nn (p : ℝ) (hb : 0 < b) (hβ : 0 < β) (hk : 0 < k) (ht : 0 < t) :
    0 ≤ signal p b β k t :=
  mul_nonneg (by positivity) (mul_nonneg
    (sub_nonneg.mpr (one_le_rpow (by norm_num) hβ.le)) (by positivity))

theorem Gap.one_side (hg : Gap p m k) (hp : 1 < p) (hk : 0 < k)
    (hb : 0 < b) (hβ : 0 < β) (he : a-d = x-y)
    (hx : 2*b ≤ x) (hy : y ≤ x/2) (ha : |a| ≤ 2*m*x) :
    signal p b β k x ≤ increment p b β a d x y := by
  have ht : 0 < x := by linarith
  have h₁ := hg.scale hp ht ha (show x/2 ≤ a-d by linarith)
  exact mul_le_mul h₁ (separated_levels hb hβ hx hy) (mul_nonneg
    (sub_nonneg.mpr (one_le_rpow (by norm_num) hβ.le)) (by positivity))
    (le_trans (by positivity) h₁)

theorem Gap.both (hg : Gap p m k) (hp : 1 < p) (hk : 0 < k)
    (hb : 0 < b) (hβ : 0 < β) (he : a-d = x-y)
    (hx : 2*b ≤ |x|) (hy : |y| ≤ |x|/2) (ha : |a| ≤ 2*m*|x|) :
    signal p b β k |x| ≤ increment p b β a d x y := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx hy ha ⊢
    exact hg.one_side hp hk hb hβ he hx ((le_abs_self _).trans hy) ha
  rw [abs_of_nonpos h] at hx hy ha ⊢
  rw [← increment_flip]
  exact hg.one_side hp hk hb hβ (by linarith) hx ((neg_le_abs _).trans hy)
    (by rwa [abs_neg])

end NonLocalLib.Application.E3.MeasureData

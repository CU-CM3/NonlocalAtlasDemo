module

public import NonLocalLib.Application.E3LowerSplit
public import NonLocalLib.Application.E3LowerProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Separating the interior cost from the exterior tail
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E]

def heightIn (q : ℝ) (o : E) (r : ℝ) (u : E → ℝ) :=
  (ball o r).indicator (fun x => level (u x)^q)

def bill (p a L β d : ℝ) (o : E) (R r : ℝ) (u : E → ℝ) (z : E × E) :=
  (L*rise p β)*(heightIn ((1+d)*(p-1)) o r u z.1 * scaled p a (R/8) (z.2-z.1) +
    (16:ℝ)^a * ((ball o r).indicator (fun _ => (1:ℝ)) z.1 *
      (ball o R)ᶜ.indicator (far p a (minus u) o) z.2))

omit [MeasurableSpace E] in
theorem bill_nn (hp : 1 < p) (hb : 0 < β) (hL : 0 ≤ L) (hR : 0 < R)
    (o : E) (a d r : ℝ) (u : E → ℝ) (z : E × E) : 0 ≤ bill p a L β d o R r u z := by
  have h := rise_pos hp hb
  refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg ?_ (scaled_nonneg _ _
    (by positivity) _)) (mul_nonneg (by positivity) (mul_nonneg ?_ ?_)))
  · exact indicator_nonneg (fun x _ => rpow_nonneg (level_pos _).le _) _
  · exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact indicator_nonneg (fun x _ => mul_nonneg (rad_nn _ _) (by positivity)) _

theorem pay_tail (hp : 1 < p) (ha : 0 ≤ a) (hR : 0 < R) (hr : r ≤ R)
    (hφ : Ramp o r (R/8) φ) (hx : x ∈ ball o r) (hx' : φ x ≠ 0)
    (hy : y ∈ ball o R → 0 ≤ u y) :
    shell a x y * clip (-u y)^(p-1) ≤
      (16:ℝ)^a * (ball o R)ᶜ.indicator (far p a (minus u) o) y := by
  by_cases he : y ∈ ball o R
  · rw [clip,max_eq_right (neg_nonpos.mpr (hy he)),zero_rpow (sub_pos.mpr hp).ne',
      mul_zero,indicator_of_notMem (notMem_compl_iff.mpr he),mul_zero]
  have hy' : y ∉ ball o r := fun h => he (ball_subset_ball hr h)
  have h := separated (by norm_num : (1:ℝ) ≤ 8) hR hr ha hx hy' (hφ.innerGap x hx')
  rw [show (2:ℝ)*8=16 by norm_num] at h
  rw [indicator_of_mem (mem_compl he),far,minus,abs_of_nonneg (nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (rpow_nonneg (nonneg _) _)

end NonLocalLib.Application.E3.Lower

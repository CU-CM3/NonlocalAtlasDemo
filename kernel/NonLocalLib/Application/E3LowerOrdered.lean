module

public import NonLocalLib.Application.E3LowerPayment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The contribution from an ordered pair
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

theorem ordered (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hR : 0 < R) (hr : r ≤ R) (hφ : Ramp o r (R/8) φ)
    (hx : x ∈ ball o R → 0 ≤ u x) (hy : y ∈ ball o R → 0 ≤ u y)
    (hxy : u y ≤ u x) (hk : shell a x y ≤ k ∧ k ≤ L*shell a x y) :
    k * gradient p u x y * (probe p β c u φ x - probe p β c u φ y) ≤
      bill p a L β d o R r u (x,y) := by
  have ht := (rad_nn a (x-y)).trans hk.1
  have h₀ := (hd.range hb).1
  have h₁ := (hd.range hb).2.1
  have hg := probe_pos p hb h₀ h₁ hφ u
  rw [gradient,PowerTest.positive hp hxy]
  by_cases he : probe p β c u φ y < probe p β c u φ x
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ht (rpow_nonneg (sub_nonneg.mpr hxy) _))
      (sub_nonpos.mpr (le_of_not_gt he))).trans (bill_nn hp hb hL hR _ _ _ _ _ _)
  have hn : φ x ≠ 0 := by
    intro h
    apply he.not_ge
    rw [probe,h,zero_rpow (zero_lt_one.trans hp).ne',mul_zero]
    exact hg y
  have hx' := hφ.inside (subset_tsupport φ (show x ∈ Function.support φ from hn))
  have hxu := hx (ball_subset_ball hr hx')
  have h₃ := split_flux hb hb' hd hxu hxy hp (hφ.pos x) (hφ.top x) (hφ.pos y) he
  have hl : φ y < φ x := by
    have hlevel : level (u y) ≤ level (u x) := by unfold level; gcongr
    exact dual_order hb h₀ (level_pos _) hlevel hp (hφ.pos _) (hφ.pos _) he
  have hg' := hφ.control x y
  rw [abs_of_nonneg (sub_nonneg.mpr hl.le),norm_sub_rev] at hg'
  have h₄ := rpow_le_rpow (sub_nonneg.mpr hl.le) hg' (zero_lt_one.trans hp).le
  have h₅ := pay_tail hp ha hR hr hφ hx' hn hy
  have h₆ := rise_pos hp hb
  have h₇ := rad_nn a (x-y)
  rw [mul_assoc]
  refine (mul_le_mul hk.2 h₃ (mul_nonneg (rpow_nonneg (sub_nonneg.mpr hxy) _)
    (sub_nonneg.mpr he.le)) (mul_nonneg hL h₇)).trans ?_
  simp only [bill,heightIn,indicator_of_mem hx',one_mul,E1InteriorCutoff.scaled]
  have he' : radial a (y-x) = shell a x y := by unfold shell radial; rw [norm_sub_rev]
  rw [he',mul_mul_mul_comm L]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  apply add_le_add _ h₅
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ h₇)
    (rpow_nonneg (level_pos _).le _)

end NonLocalLib.Application.E3.Lower

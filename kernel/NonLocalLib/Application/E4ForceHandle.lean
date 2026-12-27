module

public import NonLocalLib.Application.E4ForceWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The bounded signed test on the unit ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
def handle (p : ℝ) (u φ : E → ℝ) (x : E) := saturate 0 1 (u x)*(φ x)^p

theorem signed_id {z : ℝ} (hz : |z| ≤ 1) : saturate 0 1 z = z := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  unfold saturate limitAt
  simp only [sub_zero,min_eq_left (max_le hr zero_le_one),
    min_eq_left (max_le (show -z ≤ 1 by linarith) zero_le_one)]
  rcases le_total 0 z with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem handle_bound (hp : 0 < p) (hu : E → ℝ) (hφ : Ramp o R g φ) (x : E) :
    |handle p hu φ x| ≤ 1 := by
  rw [handle,abs_mul,abs_of_nonneg (rpow_nonneg (hφ.pos x) p)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (rpow_le_one (hφ.pos x) (hφ.top x) hp.le)).trans (sat_top one_pos _ _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem handle_vanish (hp : 0 < p) (hu : E → ℝ) (hx : x ∉ ball (0:E) (1-1/4)) :
    handle p hu (hat 0 1 (1/4)) x = 0 := by
  have hn := le_of_not_gt (mt mem_ball.mpr hx)
  rw [handle,hat,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
    (by norm_num)),min_eq_left zero_le_one,zero_rpow hp.ne',mul_zero]

theorem handle_space (hp : 1 < p) (hu : Gain.Patch μ p σ u 1 A)
    (hφ : Ramp 0 1 (1/4) φ) (hg : Integrable (gain p (dim E+σ)) μ) :
    Space μ p (dim E+σ) (handle p u φ) ∧ HasCompactSupport (handle p u φ) ∧
      tsupport (handle p u φ) ⊆ ball (0:E) 1 := by
  have hp' := zero_lt_one.trans hp
  have ht : tsupport (handle p u φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    rw [handle,he,zero_rpow hp'.ne',mul_zero]
  refine ⟨?_,IsCompact.of_isClosed_subset hφ.compact (isClosed_tsupport _) ht,ht.trans hφ.inside⟩
  exact Gain.extend_product hp' (hφ.cut.power hp) measurableSet_ball
    (sat_space hp' le_rfl one_pos hu.inside) hg

end NonLocalLib.Application.E4.Force

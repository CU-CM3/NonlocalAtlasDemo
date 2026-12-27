module

public import NonLocalLib.Application.E4GainNormalize
public import NonLocalLib.Application.E4GainRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Returning the estimate to the given ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
omit [BorelSpace E] [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem undo (hR : 0 < R) (hH : 0 < H)
    (he : EqOn v (zoom u o hR H) (ball 0 1))
    (hv : HolderOn v (ball 0 (1/2)) δ L) :
    HolderOn u (ball o (R/2)) δ (L/R^δ*H) := by
  have hi : chart o hR ⁻¹' ball o (R/2) = ball 0 (1/2) := by
    simpa only [chart_zero,mul_one_div] using chart_ball o hR 0 (1/2)
  intro x hx y hy
  obtain ⟨x,rfl⟩ := (chart o hR).surjective x
  obtain ⟨y,rfl⟩ := (chart o hR).surjective y
  have hx' : x ∈ ball (0:E) (1/2) := hi ▸ (show x ∈ chart o hR ⁻¹' ball o (R/2) from hx)
  have hy' : y ∈ ball (0:E) (1/2) := hi ▸ (show y ∈ chart o hR ⁻¹' ball o (R/2) from hy)
  have hb : ball (0:E) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h := hv x hx' y hy'
  rw [he (hb hx'),he (hb hy'),zoom,zoom,← sub_div,abs_div,abs_of_pos hH] at h
  rw [chart_dist,mul_rpow hR.le dist_nonneg]
  refine ((div_le_iff₀ hH).mp h).trans_eq ?_
  field_simp

theorem undo_all (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (h : ∀ w, Normal μ p (s*p) w → HolderOn (precise μ w) (ball 0 (1/2)) δ L)
    (hΩ : IsOpen Ω) (hu : LocalWeak μ Ω p (dim E+s*p) ∞ 0 u)
    (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
    HolderOn (precise μ u) (ball o (R/2)) δ (L/R^δ*height μ p s u o R) := by
  have hp' : 1 < p := by linarith
  have hp₀ := zero_lt_one.trans hp'
  intro x hx y hy
  have h₀ := remove_height (height_nn μ p s u o hR)
    (Y := |precise μ u x-precise μ u y|) (K := L/R^δ*dist x y^δ)
  refine le_trans (h₀ ?_) (le_of_eq (by ring))
  intro H hH hh
  have hz := normalize hp' hs hs' hΩ hu hR hi hH hh
  have he := pointwise_zoom hp' (mul_pos hs hp₀) (mul_lt_of_lt_one_left hp₀ hs')
    hΩ hu hR (ball_subset_closedBall.trans hi) hz
  exact (undo hR hH he (h _ hz) x hx y hy).trans_eq (by ring)

#print axioms undo_all

end NonLocalLib.Application.E4.Gain

module

public import NonLocalLib.Application.E4GainTesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Uniform bounds on translated subballs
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

section
omit [Nontrivial E]
def carry (μ : Measure E) (p σ : ℝ) :=
  (1/2:ℝ)^(-σ)*price μ p σ + (2*(1/(1/2:ℝ)))^(dim E+σ)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem carry_nn (μ : Measure E) (p σ : ℝ) : 0 ≤ carry μ p σ :=
  add_nonneg (mul_nonneg (by positivity) (price_nn' _ _ _)) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem shifted_in (h : r+‖ξ‖ ≤ R) (hx : x ∈ ball (0:E) r) :
    x+ξ ∈ ball (0:E) R := by
  simp only [mem_ball,dist_zero_right] at hx ⊢
  exact (norm_add_le _ _).trans_lt ((add_lt_add_left hx _).trans_le h)

end

theorem Normal.patch (h : Normal μ p σ u)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hr : 1/2 ≤ r) (hi : r+‖ξ‖ < 1) :
    Patch μ p σ (moveBy u ξ) r (carry μ p σ) := by
  have h₀ : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.le
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hx : ξ ∈ ball (0:E) (1-1/2) := by
    simp only [mem_ball,dist_zero_right];linarith
  have hi' : ball ((0:E)+ξ) r ⊆ ball (0:E) 1 := by
    intro x h'
    rw [zero_add,mem_ball,dist_eq_norm] at h'
    simpa using shifted_in hi.le (show x-ξ ∈ ball (0:E) r by simpa using h')
  have hm := inside_move μ (0:E) ξ r
  refine ⟨space_move hm (restrict_space h.inside hi'),?_,remote_move h.remote ξ,?_,
    h.weak.move (fun _ => shifted_in hi.le)⟩
  · exact hm.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hi' h.cap)
  rw [moved_tail,zero_add]
  refine (remote_mono h.remote ξ (by norm_num : (0:ℝ)<1/2) hr).trans ?_
  have h₂ := nearby_tail hp h₀ (by norm_num : (0:ℝ)<1/2) hx zero_le_one h.cap hg h.remote
  rw [one_rpow,one_mul] at h₂
  exact h₂.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) h.tail))

theorem Normal.center (h : Normal μ p σ u)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hr : 1/2 ≤ r) (hi : r < 1) :
    Patch μ p σ u r (carry μ p σ) := by
  have he : moveBy u 0 = u := by funext x;simp [moveBy]
  have hh := h.patch hp hs hs' hr (by simpa using hi : r+‖(0:E)‖ < 1)
  rwa [he] at hh

end NonLocalLib.Application.E4.Gain

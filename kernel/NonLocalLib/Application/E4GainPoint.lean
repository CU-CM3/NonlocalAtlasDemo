module

public import NonLocalLib.Application.E4GainSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A simultaneous admissible pair for the representative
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
omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] in
theorem sample_subset (hx : x ∈ ball (0:E) (1/2)) (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < b) :
    ball x (sampling h b) ⊆ ball (0:E) (3/4) := by
  have hs : sampling h b ≤ 1/8 := by
    exact mul_le_of_le_one_right (by norm_num) (rpow_le_one hh.le hh' hb.le)
  intro z hz
  rw [mem_ball] at hx hz ⊢
  linarith [dist_triangle z x (0:E)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem paired_values (hi : (3:ℝ)/4 + ‖ξ‖ < 1)
    (h : v =ᵐ[μ.restrict (ball (0:E) 1)] u) :
    ∀ᵐ z ∂μ.restrict (ball (0:E) (3/4)), v z = u z ∧ v (z+ξ) = u (z+ξ) := by
  have hm := (measurePreserving_add_right μ ξ).restrict_preimage
    (show MeasurableSet (ball (0:E) 1) from measurableSet_ball)
  have hs : ball (0:E) (3/4) ⊆ (fun z => z+ξ) ⁻¹' ball (0:E) 1 := fun _ => shifted_in hi.le
  exact (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) h).and
    (ae_restrict_of_ae_restrict_of_subset hs (hm.quasiMeasurePreserving.ae h))

theorem good (hc : PowerBound μ p s q D (3/4) C)
    (hu : Normal μ p (s*p) u) (hv : v =ᵐ[μ.restrict (ball (0:E) 1)] u)
    (hb : 0 < b) (hD : δ*q+b*dim E ≤ D) (hx : x ∈ ball (0:E) (1/2))
    (hξ : 0 < ‖ξ‖) (hξ' : ‖ξ‖ < 1/4) :
    ∃ z ∈ ball x (sampling ‖ξ‖ b), |v (z+ξ)-v z| ≤ sampleConst μ q C*‖ξ‖^δ := by
  have hi : (3:ℝ)/4 + ‖ξ‖ < 1 := by linarith
  have hm := sample_subset hx hξ (by linarith) hb
  have h₀ := (hc.estimate hu hi).subset (fun _ => by positivity) hm
  have h₁ := ae_restrict_of_ae_restrict_of_subset hm (paired_values hi hv)
  have h₂ := sample_strict μ x hc.size_nonneg hc.positive hD hξ (by linarith)
  obtain ⟨z,hz,⟨he,hf⟩,hh⟩ := select_point measurableSet_ball measure_ball_lt_top.ne h₀ h₁ h₂
  refine ⟨z,hz,?_⟩
  rw [he,hf]
  exact le_of_not_gt (fun h => hh.not_gt (rpow_lt_rpow
    (mul_pos (sampleConst_pos μ q hc.size_nonneg) (rpow_pos_of_pos hξ δ)).le h hc.positive))

end NonLocalLib.Application.E4.Gain

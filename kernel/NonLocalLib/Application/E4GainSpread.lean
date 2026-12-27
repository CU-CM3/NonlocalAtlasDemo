module

public import NonLocalLib.Application.E4GainNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Averaging the comparison on a ball of the displacement radius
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
omit [Nontrivial E] in
theorem spread_mass (hi : r+‖ξ‖ ≤ R) (hw : Measurable w)
    (h : Mass ((μ.restrict (ball (0:E) R)).prod (μ.restrict (ball (0:E) R)))
      (density q a w) C) :
    Mass ((μ.restrict (ball (0:E) r)).prod (μ.restrict (ball (0:E) R)))
      (spread q a ξ w) ((2^q*(2*‖ξ‖)^a)*(C+C)) := by
  have h₀ (S : Set E) (hS : S ⊆ ball (0:E) R) :
      Mass ((μ.restrict S).prod (μ.restrict (ball (0:E) R))) (density q a w) C := by
    rw [Measure.prod_restrict] at h ⊢
    exact h.subset (dens_pos _ _ _) (prod_mono hS (Subset.refl _))
  have hh := h₀ _ (ball_subset_ball (show r ≤ R by linarith [norm_nonneg ξ]))
  have hv := (inside_move μ (0:E) ξ r).prod (MeasurePreserving.id (μ.restrict (ball (0:E) R)))
  have hu := (h₀ _ (moved_inside hi)).pull hv (dens_meas _ _ hw)
  exact (hu.add hh).scale (by positivity)

theorem average_fiber (hq : 0 < q) (ha : 0 ≤ a)
    (hξ : ξ ≠ 0) (hi : r+‖ξ‖ ≤ R) (hx : x ∈ ball (0:E) r)
    (hh : Integrable (fun y => spread q a ξ w (x,y)) (μ.restrict (ball (0:E) R))) :
    unitVol μ * ‖ξ‖^(dim E) * |diff w ξ x|^q ≤
      ∫ y in ball (0:E) R, spread q a ξ w (x,y) ∂μ := by
  have hn := norm_pos_iff.mpr hξ
  have hs : ball x ‖ξ‖ ⊆ ball (0:E) R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x (0:E)]
  have hm := hh.mono_measure (Measure.restrict_mono hs le_rfl)
  have hc : IsFiniteMeasure (μ.restrict (ball x ‖ξ‖)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hl : (∫ _ in ball x ‖ξ‖, |diff w ξ x|^q ∂μ) ≤
      ∫ y in ball x ‖ξ‖, spread q a ξ w (x,y) ∂μ := by
    refine integral_mono_ae (integrable_const _) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact near_average hq ha hy w
  rw [setIntegral_const,smul_eq_mul,volume_formula μ x hn] at hl
  exact hl.trans (setIntegral_mono_set hh (Eventually.of_forall
    (fun y => spread_nn _ _ _ _ _)) (Eventually.of_forall hs))

end NonLocalLib.Application.E4.Gain

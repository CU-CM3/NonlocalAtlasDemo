module

public import NonLocalLib.Application.H9ContinueErrorContinuity
public import NonLocalLib.Application.H9ContinueErrorIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Integrated kernel bounds for all corrected starting modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {D : ℝ} {f : ℂ → ℂ}

theorem Stable.grid (h : Stable k α cfl β θ) (hτ : 0 < τ) (ht : τ ≤ t) :
    Sector τ t⁻¹ (cutoffRadius τ θ) θ := by
  have hp := hτ.trans_le ht
  apply cutoff_sector hτ (inv_pos.mpr hp) _ h.angle h.limit
  rw [← div_eq_mul_inv]
  exact ((div_le_one hp).mpr ht).trans (by linarith only [Real.pi_gt_three])

def integratedCost (θ q C D : ℝ) := max 1 (contourCost θ q (max C D))

theorem integratedCost_pos (θ q C D : ℝ) : 0 < integratedCost θ q C D :=
  lt_max_of_lt_left zero_lt_one

theorem integrate_at [NormedSpace ℝ E] (g : Sector τ t⁻¹ R θ) (hc : 0 < C)
    (hf : ContinuousOn F (truncatedPoints τ θ)) (hg : ContinuousOn G (sectorPoints θ))
    (hi : ∀ r φ : ℝ, 0 < r → (τ*r,φ) ∈ region θ →
      ‖F (point r φ) - G (point r φ)‖ ≤ C * τ^k * r^(q-1))
    (ho : ∀ r φ : ℝ, R < r → (φ = θ ∨ φ = -θ) → ‖G (point r φ)‖ ≤ D * r^(q-1-k)) :
    ‖finiteContour t t⁻¹ R θ F - fullContour t t⁻¹ θ G‖ ≤ integratedCost θ q C D * τ^k * t^(-q) := by
  have ht := inv_pos.mp g.radius
  have hs := g.step
  have hp (r φ : ℝ) (hr : 0 < r) (hx : (τ*r,φ) ∈ region θ) :
      ‖F (point r φ) - G (point r φ)‖ ≤ max C D * τ^k * r^(q-1) :=
    (hi _ _ hr hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  have h : comparison F G k t τ R θ q (max C D) := by
    refine ⟨hc.le.trans (le_max_left _ _),truncated_paths g hf,sector_paths g hg,?_,?_,?_⟩
    · exact fun _ _ hr hR hφ => hp _ _ (g.radius.trans_le hr) (g.ray_region hr hR hφ)
    · intro r φ hr hφ
      have hr' := (g.radius.trans_le g.ray).trans hr
      exact (ho r φ hr hφ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact fun _ hφ => hp _ _ g.radius (g.arc_region hφ)
  exact (h.estimate g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

def modeIntegral (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ : ℝ) (cfl : Prop) (a : ℝ)
    (f : ℂ → ℂ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ t : ℝ, 0 < τ → τ ≤ t →
    smallStep M α cfl a τ →
      ‖finiteContour t t⁻¹ (cutoffRadius τ θ) θ (discreteMode M k m α τ f) -
        fullContour t t⁻¹ θ (continuousMode M m α)‖ ≤ C * τ^k * t^(α + m - 1 - k)

variable [CompleteSpace E]

theorem integrated_mode (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hf : ContinuousOn f {(1:ℂ)}ᶜ) (he : modeEstimate M k m α θ cfl a f) :
    modeIntegral M k m α θ cfl a f := by
  obtain ⟨C,hC,h₁⟩ := he
  obtain ⟨D,_,h₂⟩ := continuous_mode_bound h hm
  let q : ℝ := (k:ℝ)-m-α+1
  refine ⟨integratedCost θ q C D,integratedCost_pos _ _ _ _,fun τ t ht hτ hs => ?_⟩
  have g := h.grid ht hτ
  have hθ := Real.pi_div_two_pos.trans h.angle
  rw [show α+(m:ℝ)-1-k = -q by unfold q; ring]
  apply integrate_at g hC (discrete_cont h hm ha hb ht hs m hf) (exact_cont h hm m)
  · intro r φ hr hp
    rw [show q-1=(k:ℝ)-m-α by unfold q; ring]
    exact h₁ _ _ _ ht hr hp hs
  · intro r φ hr hφ
    rw [show q-1-k = -(m:ℝ)-α by unfold q; ring]
    exact h₂ _ _ _ ((g.radius.trans_le g.ray).trans hr)
      (by rcases hφ with rfl|rfl <;> simp [abs_of_pos hθ])

#print axioms integrated_mode

end NonLocalLib.Application.H9Continue

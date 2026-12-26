module

public import NonLocalLib.Application.H9ContinueErrorRemainder
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Continuous impulse bounds on the last time cell

There is no full grid interval left when the source lies on the
last cell. Instead of inserting a zero time in a singular estimate,
we use the actual positive lag for the continuous solution.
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

variable {M : Submodule ℂ (E × E)} {ξ : ℝ}

theorem constant_contour_zero [NormedSpace ℝ E] (t δ R θ : ℝ) :
    finiteContour t δ R θ (fun _ => (0:E)) = 0 := by
  simp [finiteContour,contour,branch]

theorem continuous_bound [NormedSpace ℝ E] (h : Stable k α cfl β θ)
    (hf : ContinuousOn F (sectorPoints θ)) (hc : 0 < C) (ht : 0 < t)
    (he : ∀ r φ : ℝ, 0 < r → |φ| ≤ θ → ‖F (point r φ)‖ ≤ C * r^(q-1)) :
    ‖fullContour t t⁻¹ θ F‖ ≤ integratedCost θ q C C * t^(-q) := by
  have g := h.grid ht le_rfl
  have hθ := Real.pi_div_two_pos.trans h.angle
  have hi (r φ : ℝ) (hr : 0 < r) (hp : (t*r,φ) ∈ region θ) :
      ‖(0:E)-F (point r φ)‖ ≤ C * t^0 * r^(q-1) := by
    simpa using he _ _ hr (h.bounds hp).2.2
  have ho (r φ : ℝ) (hr : cutoffRadius t θ < r) (hφ : φ = θ ∨ φ = -θ) :
      ‖F (point r φ)‖ ≤ C * r^(q-1-(0:ℕ)) := by
    simpa using he r φ ((g.radius.trans_le g.ray).trans hr)
      (by rcases hφ with rfl|rfl <;> simp [abs_of_pos hθ])
  simpa [constant_contour_zero] using
    integrate_at g hc (continuousOn_const (c := (0:E))) hf hi ho

variable [CompleteSpace E]

theorem continuous_initial (h : Stable k α cfl β θ) (hm : sectorial M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ‖fullContour t t⁻¹ θ (continuousMode M m α)‖ ≤ C * t^(α+m-1) := by
  obtain ⟨D,hD,hf⟩ := continuous_mode_bound h hm
  let q := 1-(m:ℝ)-α
  refine ⟨integratedCost θ q D D,integratedCost_pos _ _ _ _,fun t ht => ?_⟩
  rw [show α+m-1 = -q by unfold q; ring]
  apply continuous_bound h (exact_cont h hm m) hD ht
  intro r φ hr hφ
  rw [show q-1 = -(m:ℝ)-α by unfold q; ring]
  exact hf _ _ _ hr hφ

def derivativeMode (M : Submodule ℂ (E × E)) (k : ℕ) (α : ℝ) (z : ℂ) :=
  z • continuousMode M k α z

theorem derivative_initial (h : Stable k α cfl β θ) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ‖fullContour t t⁻¹ θ (derivativeMode M k α)‖ ≤ C * t^(α+k-2) := by
  obtain ⟨D,hD,hf⟩ := continuous_mode_bound h hm
  let q := 2-(k:ℝ)-α
  refine ⟨integratedCost θ q D D,integratedCost_pos _ _ _ _,fun t ht => ?_⟩
  rw [show α+k-2 = -q by unfold q; ring]
  apply continuous_bound (F := derivativeMode M k α) h (continuousOn_id.smul (exact_cont h hm k)) hD ht
  intro r φ hr hφ
  rw [derivativeMode,norm_smul,point_norm hr.le]
  refine (mul_le_mul_of_nonneg_left (hf _ _ _ hr hφ) hr.le).trans_eq ?_
  rw [show q-1 = 1+(-(k:ℝ)-α) by unfold q; ring,Real.rpow_add hr,Real.rpow_one]
  ring

#print axioms continuous_initial
#print axioms derivative_initial

end NonLocalLib.Application.H9Continue

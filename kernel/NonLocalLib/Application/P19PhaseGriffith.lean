module
public import NonLocalLib.Application.P19PhaseControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From the auxiliary bond energy to the Griffith coefficients in (7.13)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {X V : ℕ → ℝ → SliceField U ℝ} {Y L dL : ℝ → SliceField U ℝ}
    {δ l : ℕ → ℝ} {s : ∀ n t, State U (X n t)} {σ : ℕ → ℕ}

open NonLocalLib.Application.P18.ScalarSections

def griffithSlice (U : Set (Body 2)) (w : Body 2 → ℝ) (μ γ C : ℝ) : Prop :=
  arcCover (genuineJump U w) ∧ ∃ r : Variation U (genuineJump U w) w, Faithful r ∧
    meanGradient U w r.grad ∧ MemLp r.grad 2 (volume.restrict U) ∧
    surface 1 (Body 2) (genuineJump U w) < ∞ ∧
    μ / 2 * (∫ x in U, ‖r.grad x‖^2) + γ * (surface 1 (Body 2)).real (genuineJump U w) < C

def transfer (μ γ : ℝ) := max (μ / 2 / (Real.pi * 1 * radialMass 2 unitWeight))
  (γ / (2 * Real.pi * 1 * radialMass 2 unitWeight))

theorem transfer_slice (hμ : 0 < μ) {w : Body 2 → ℝ}
    (hw : atTime U w 1 1 unitWeight C) :
    griffithSlice U w μ γ (transfer μ γ * C + 1) := by
  obtain ⟨ha,r,hf,hm,hg,hj,h⟩ := hw
  refine ⟨ha,r,hf,hm,hg,hj,?_⟩
  have hr := positive_moment
  have h₁ : 0 < Real.pi * 1 * radialMass 2 unitWeight := by positivity
  have h₂ : 0 < 2 * Real.pi * 1 * radialMass 2 unitWeight := by positivity
  have hu : μ / 2 ≤ transfer μ γ * (Real.pi * 1 * radialMass 2 unitWeight) :=
    (div_le_iff₀ h₁).mp (le_max_left _ _)
  have hv : γ ≤ transfer μ γ * (2 * Real.pi * 1 * radialMass 2 unitWeight) :=
    (div_le_iff₀ h₂).mp (le_max_right _ _)
  have hp : 0 ≤ transfer μ γ := le_trans (div_nonneg (half_pos hμ).le h₁.le) (le_max_left _ _)
  refine lt_of_le_of_lt ?_ (lt_add_one _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hp)
  rw [LEFM,mul_add,← mul_assoc (transfer μ γ) (Real.pi * 1 * radialMass 2 unitWeight),
    ← mul_assoc (transfer μ γ) (2 * Real.pi * 1 * radialMass 2 unitWeight)]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right hv measureReal_nonneg)

#print axioms transfer_slice

end NonLocalLib.Application.P19.Phase

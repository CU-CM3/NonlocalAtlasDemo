module

public import NonLocalLib.Kernel.RayleighFlow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.ProfileProjection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The leading mode at the variational decay rate
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E →L[ℝ] E} {u v : ℝ → E}

def normalized (b : ℝ) (u : ℝ → E) (t : ℝ) := exp (b*t) • u t

def shift (A : E →L[ℝ] E) (b : ℝ) := A + b • (1 : E →L[ℝ] E)

theorem norm_trajectory {A : E →L[ℝ] E} {b : ℝ}
    (h : ∀ t, 0 ≤ t → ⟪u t,A (u t)⟫ ≤ -b*‖u t‖^2) :
    ∀ t, 0 ≤ t → ⟪normalized b u t,shift A b (normalized b u t)⟫ ≤ 0 := by
  intro t ht
  have he : ⟪u t,shift A b (u t)⟫ ≤ 0 := by
    change ⟪u t,A (u t) + b • u t⟫ ≤ 0
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith only [h t ht]
  rw [normalized,map_smul,real_inner_smul_left,real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le he)

theorem contraction {A : E →L[ℝ] E} {b : ℝ}
    (hu : Orbit A u) (h : ∀ t, 0 ≤ t → ⟪u t,A (u t)⟫ ≤ -b*‖u t‖^2) {t : ℝ} (ht : 0 ≤ t) :
    ‖normalized b u t‖ ≤ ‖u 0‖ := by
  have hdec := decreasing (D:=shift A b) (u:=normalized b u) (boosted hu) (norm_trajectory h)
  have h₁ := hdec (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have he : normalized b u 0 = u 0 := by simp [normalized]
  change ‖normalized b u t‖ ^ 2 ≤ ‖normalized b u 0‖ ^ 2 at h₁
  rw [he] at h₁
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁

theorem projection_limit [CompleteSpace E] {A : E →L[ℝ] E} {b : ℝ}
    (hs : Symmetric A) (hu : Orbit A u) (h : ∀ t, 0 ≤ t → ⟪u t,A (u t)⟫ ≤ -b*‖u t‖^2) :
    ∃ q, Tendsto (normalized b u) atTop (𝓝 q) ∧ Projects (shift A b) (u 0) q := by
  have he : normalized b u 0 = u 0 := by simp [normalized]
  rw [← he]
  exact endpoint (shifted_symm hs b) (boosted hu) (norm_trajectory h)

end NonLocalLib.Kernel.ProfileFlow

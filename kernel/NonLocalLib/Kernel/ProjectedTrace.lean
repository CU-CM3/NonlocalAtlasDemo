module
public import NonLocalLib.Kernel.EnergyTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality for the trace projected onto a second subspace

The test load is the orthogonal projection of the trace error. The
dual problem therefore only needs approximation on that subspace.
A separate estimate handles the component orthogonal to the load.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ProjectedTrace
open scoped RealInnerProductSpace
open NonLocalLib.Kernel.Energy

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (W : Submodule ℝ H) [W.HasOrthogonalProjection]

theorem pair (e : H) : ⟪e,W.starProjection e⟫ = ‖W.starProjection e‖ ^ 2 := by
  have he := Submodule.starProjection_inner_eq_zero e _ (W.starProjection_apply_mem e)
  rw [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_sq] at he
  exact he

theorem split_sq (e : H) :
    ‖e‖ ^ 2 = ‖e - W.starProjection e‖ ^ 2 + ‖W.starProjection e‖ ^ 2 := by
  rw [norm_sub_sq_real,pair]
  ring

variable [CompleteSpace H] [CompleteSpace E] (J : E →L[ℝ] H)
  {V : Submodule ℝ E} {x v : E}

theorem projected_identity (gal : Galerkin V x v) {w : E} (hw : w ∈ V) :
    let p := W.starProjection (J (x-v))
    ‖p‖^2 = ⟪x-v,J.adjoint p-w⟫ := by
  dsimp only
  rw [inner_sub_right,gal.orthogonal _ hw,sub_zero,J.adjoint_inner_right,pair]

theorem projected_bound (gal : Galerkin V x v) {C : ℝ} (hC : 0 ≤ C)
    (dual : ∀ p ∈ W, ∃ t ∈ V, ‖J.adjoint p - t‖ ≤ C * ‖p‖) :
    ‖W.starProjection (J (x-v))‖ ≤ C * ‖x-v‖ := by
  let p := W.starProjection (J (x-v))
  change ‖p‖ ≤ _
  by_cases hz : p = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  obtain ⟨t,ht,he⟩ := dual p (W.starProjection_apply_mem _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  calc
    ‖p‖ * ‖p‖ = ⟪x-v,J.adjoint p-t⟫ := by rw [← sq]; exact projected_identity W J gal ht
    _ ≤ ‖x-v‖ * ‖J.adjoint p-t‖ := real_inner_le_norm _ _
    _ ≤ ‖x-v‖ * (C * ‖p‖) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = _ := by ring

theorem error (gal : Galerkin V x v) {A C : ℝ} (hC : 0 ≤ C)
    (tail : ‖J (x-v) - W.starProjection (J (x-v))‖ ≤ A * ‖x-v‖)
    (dual : ∀ p ∈ W, ∃ t ∈ V, ‖J.adjoint p - t‖ ≤ C * ‖p‖) :
    ‖J x - J v‖ ≤ (A+C) * ‖x-v‖ := by
  rw [← map_sub,add_mul]
  exact (norm_le_norm_sub_add _ (W.starProjection (J (x-v)))).trans
    (add_le_add tail (projected_bound W J gal hC dual))

#print axioms pair
#print axioms split_sq
#print axioms projected_identity
#print axioms projected_bound
#print axioms error

end NonLocalLib.Kernel.ProjectedTrace

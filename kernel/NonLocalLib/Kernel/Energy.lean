module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-!
# Orthogonal energy errors

All equations use the energy inner product. The discrete space need not be
complete when the discrete solution is already given. Projection constructs
the discrete solution whenever the space admits an orthogonal projection.
-/

public section

open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W V : Submodule ℝ E} {u v w : E}

/-- The two properties of a conforming Galerkin approximation in energy norm. -/
structure Galerkin (W : Submodule ℝ E) (u v : E) : Prop where
  mem : v ∈ W
  orthogonal : ∀ z ∈ W, ⟪u - v, z⟫ = 0

/-- Obtain energy orthogonality by subtracting the two weak equations. -/
theorem of_equations (f : E → ℝ) (hv : v ∈ W)
    (continuous : ∀ z ∈ W, ⟪u, z⟫ = f z)
    (discrete : ∀ z ∈ W, ⟪v, z⟫ = f z) : Galerkin W u v := by
  refine ⟨hv, fun z hz => ?_⟩
  rw [inner_sub_left, continuous z hz, discrete z hz, sub_self]

/-- Orthogonal projection is the conforming solution. -/
theorem projected (W : Submodule ℝ E) [W.HasOrthogonalProjection] (u : E) :
    Galerkin W u (W.starProjection u) :=
  ⟨W.starProjection_apply_mem u, fun z hz => W.starProjection_inner_eq_zero u z hz⟩

/-- Orthogonality is transitive through nested trial spaces. -/
theorem Galerkin.nested (h : Galerkin W u v) (g : Galerkin V v w)
    (inc : V ≤ W) : Galerkin V u w := by
  refine ⟨g.mem, fun z hz => ?_⟩
  rw [← sub_add_sub_cancel u v w, inner_add_left, h.orthogonal z (inc hz),
    g.orthogonal z hz, zero_add]

/-- The squared energy error equals the residual evaluated on the error,
with the discrete term eliminated by symmetry. -/
theorem Galerkin.error_sq (h : Galerkin W u v) : ‖u - v‖ ^ 2 = ⟪u, u - v⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_comm (u - v) v,
    h.orthogonal v h.mem, sub_zero]

/-- Exact splitting for any competing trial function. -/
theorem Galerkin.pythagoras (h : Galerkin W u v) (hw : w ∈ W) :
    ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 := by
  rw [← sub_add_sub_cancel u v w, norm_add_sq_real, h.orthogonal _ (W.sub_mem h.mem hw),
    mul_zero, add_zero]

/-- Best approximation with constant one. -/
theorem Galerkin.best (h : Galerkin W u v) (hw : w ∈ W) : ‖u - v‖ ≤ ‖u - w‖ := by
  nlinarith only [h.pythagoras hw, norm_nonneg (u - w), sq_nonneg ‖v - w‖]

/-- Best approximation as an attained infimum, also for a nonclosed trial
space if a conforming solution is already available. -/
theorem Galerkin.best_eq (h : Galerkin W u v) :
    ‖u - v‖ = ⨅ z : W, ‖u - (z : E)‖ := by
  apply le_antisymm
  · exact le_ciInf fun z => h.best z.property
  · exact ciInf_le (show BddBelow (Set.range fun z : W => ‖u - (z : E)‖) from
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩) ⟨v, h.mem⟩

end NonLocalLib.Kernel.Energy

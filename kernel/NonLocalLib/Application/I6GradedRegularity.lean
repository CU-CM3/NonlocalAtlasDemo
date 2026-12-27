module

public import NonLocalLib.Application.I6GradedUncap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the order needed by the control error estimate

The projection is controlled only on the ordinary base energy space. Applying an exact finite cutoff to the adjoint and absorbing the high frequencies yields the regularity of the optimal control relative to the projection of zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

namespace Slab
variable (D : Slab B E s Y) [CompleteSpace H] [CompleteSpace E]
    {M₀ J₀ : ℝ}


open NonLocalLib.Kernel.Optimality

variable {K : Set H} {μ C R T : ℝ} {z z₀ u : H}

theorem shifted_control (hμ : 0 < μ) (P : B.Clips K μ z₀ C)
    (hz : z ∈ K) (h : Stationary (Mesh.state D.J) u μ K z)
    (h₀ : B.sob (1-s) z₀ R) (hu : B.sob (1-s) u T) :
    ∃ W, B.sob 1 (z-z₀) W := by
  let S := Mesh.state D.J
  let p := S (S z - u)
  have h₁ (x : H) (hx : x ∈ K) : 0 ≤ ⟪μ • z+p,x-z⟫ := by
    have he : ⟪p,x-z⟫ = ⟪S z-u,S (x-z)⟫ :=
      Mesh.symmetric D.J (S z-u) (x-z)
    rw [inner_add_left,real_inner_smul_left,he,add_comm]
    exact h x hx
  have hj := Base.clip_positive hμ P.1
  exact ⟨_,Base.uncap (z-z₀) p C (Base.clipFactor μ C)
    (fixed s B.c (Base.clipFactor μ C) ‖z-z₀‖ R T) (P.capped hμ hz h₁)
    (fun _ hm S => D.adjoint_capped hj hm S z h₀ hu)⟩

theorem control_regularity (hμ : 0 < μ) (P : B.Clips K μ z₀ C)
    (hz : z ∈ K) (h : Stationary (Mesh.state D.J) u μ K z)
    (h₀ : B.sob (1-s) z₀ R) (hu : B.sob (1-s) u T) :
    ∃ W, B.sob (1-s) z W := by
  obtain ⟨W,hw⟩ := D.shifted_control hμ P hz h h₀ hu
  have hneg : B.sob (1-s) (-z₀) R := by
    refine ⟨h₀.1,fun S => ?_⟩
    simpa only [inner_neg_right,neg_sq] using h₀.2 S
  have hs : 1-s ≤ 1 := by linarith [D.order.1]
  have hi := (hw.embed_le hs).sub hneg
  rw [sub_neg_eq_add,sub_add_cancel] at hi
  exact ⟨_,hi⟩

#print axioms control_regularity

end Slab

end NonLocalLib.Application.I6.Graded

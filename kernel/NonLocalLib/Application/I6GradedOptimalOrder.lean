module

public import NonLocalLib.Application.I6GradedUniform
public import NonLocalLib.Application.I6GradedSynthesis
public import NonLocalLib.Application.I6GradedAdjointMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering an ordinary first-order control by identifying the projected adjoint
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

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G T : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup T] [Module ℝ T] [Lattice T]
    {B : Base (Lp ℝ 2 ν) F}

namespace LatticeData
variable (L : LatticeData B G T) {lo hi : G} {μ : ℝ}

variable [CompleteSpace F] [CompleteSpace E] {D : Slab B E s Y}

theorem optimal_H1 (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    {z u : Lp ℝ 2 ν} {R : ℝ} (hu : B.sob (1-s) u R)
    (hz : z ∈ boxOf ν (L.val lo) (L.val hi))
    (opt : Stationary (Mesh.state D.J) u μ (boxOf ν (L.val lo) (L.val hi)) z) :
    ∃ w : G, L.val w = z ∧ (s ≤ 1/2 → L.trace w = 0) := by
  have hr := L.admissible_order hab hm sign hu hz opt
  obtain ⟨g,hg⟩ := (Mesh.adjoint_reg D hr hu).realize
  let w := L.clipped lo hi μ g
  have h₁ : 0 ≤ ⟪μ • z+B.inc g,w-z⟫ := by
    have he : ⟪Mesh.state D.J (Mesh.state D.J z-u),w-z⟫ =
        ⟪Mesh.state D.J z-u,Mesh.state D.J (w-z)⟫ :=
      Mesh.symmetric D.J _ _
    rw [hg,inner_add_left,real_inner_smul_left,he,add_comm]
    exact opt w (L.feasible hab μ g)
  have h₂ := Base.projection_pair h₁ (L.optimal hm g hz)
  rw [sub_self,norm_zero] at h₂
  have eq : z = w := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h₂ hm) (norm_nonneg _)))
  refine ⟨clamp lo hi (L.form ((-μ⁻¹) • g)),eq.symm,fun h => ?_⟩
  rw [L.clamp_trace,L.clamp_zero lo hi (sign h)]

#print axioms optimal_H1

end LatticeData

end NonLocalLib.Application.I6.Graded

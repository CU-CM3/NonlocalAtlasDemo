module

public import NonLocalLib.Application.I6GradedBoxProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A control-space embedding constant independent of the optimum and the mesh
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


theorem embedding (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ C, 1 ≤ C ∧ ∀ w, (s ≤ 1/2 → L.trace w = 0) → B.sob (1-s) (L.val w) (C*‖w‖) := by
  rcases le_or_gt s (1/2) with small|large
  · let K := B.embed (1-(1-s)) * Real.sqrt L.A
    refine ⟨max 1 K,le_max_left _ _,fun w sign => ?_⟩
    obtain ⟨v,hv,h⟩ := L.ker w (sign small)
    have h₁ : ‖v‖ ≤ Real.sqrt L.A * ‖w‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt L.nonneg]
      exact h
    have h₂ := (B.sob_energy v).mono h₁
    rw [← L.image,hv] at h₂
    apply (h₂.embed_le (by linarith [hs.1] : 1-s ≤ 1)).mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨C,hc,h⟩ := L.lower (1-s) ⟨by linarith [hs.2],by linarith⟩
  exact ⟨max 1 C,le_max_left _ _,fun w _ =>
    (h w).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

variable [CompleteSpace E] {D : Slab B E s Y}

theorem admissible_order (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    {z u : Lp ℝ 2 ν} {R : ℝ} (hu : B.sob (1-s) u R)
    (hz : z ∈ boxOf ν (L.val lo) (L.val hi))
    (opt : Stationary (Mesh.state D.J) u μ (boxOf ν (L.val lo) (L.val hi)) z) :
    B.sob (1-s) z (B.size (1-s) z) := by
  obtain ⟨_,_,h₀⟩ := L.from_boundary (w:=clamp lo hi 0) D.order
    (fun h => L.clamp_zero lo hi (sign h))
  obtain ⟨Q,hQ⟩ := D.control_regularity hm (L.clips hab hm) hz opt h₀ hu
  exact hQ.exact_norm.1

end LatticeData

end NonLocalLib.Application.I6.Graded

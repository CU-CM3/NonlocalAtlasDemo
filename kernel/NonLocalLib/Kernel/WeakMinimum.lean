module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak compactness and the direct method

A shared argument for a closed convex control set and for an obstacle
with a fixed conserved mass. The functional need only be weakly lower
semicontinuous on the admissible set. No compact embedding in physical
space is required for the coercive part of the functional.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.WeakMinimum
open scoped RealInnerProductSpace
open Set Filter Topology

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The point of the real Hilbert space represented by a weak dual functional. -/
def point (w : WeakDual ℝ Z) : Z := (InnerProductSpace.toDual ℝ Z).symm w.toStrongDual

theorem test (f : StrongDual ℝ Z) : Continuous (fun w => f (point w)) := by
  let y := (InnerProductSpace.toDual ℝ Z).symm f
  have eq : (fun w : WeakDual ℝ Z => f (point w)) = fun w => w y := by
    funext w
    have hy : ⟪y, point w⟫ = f (point w) := InnerProductSpace.toDual_symm_apply
    rw [← hy, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [eq]
  exact WeakDual.continuous_eval continuous_id _

/-- Every positive symmetric quadratic form is weakly lower semicontinuous.
At a fixed point its tangent affine functional is a continuous lower support. -/
theorem quadratic (B : Z →L[ℝ] Z →L[ℝ] ℝ) (symm : ∀ u v, B u v = B v u)
    (pos : ∀ u, 0 ≤ B u u) (f : StrongDual ℝ Z) :
    LowerSemicontinuous (fun w => B (point w) (point w) / 2 - f (point w)) := by
  intro w t ht
  let v := point w
  have support (z : Z) : B v z - B v v / 2 - f z ≤ B z z / 2 - f z := by
    have h := pos (z - v)
    simp only [map_sub] at h
    change 0 ≤ (B z z - B v z) - (B z v - B v v) at h
    rw [symm z v] at h
    linarith only [h]
  have localBound : ∀ᶠ a in 𝓝 w, t < B v (point a) - B v v / 2 - f (point a) := by
    have c : Continuous (fun a => B v (point a) - B v v / 2 - f (point a)) :=
      ((test (B v)).sub continuous_const).sub (test f)
    apply c.continuousAt.eventually (lt_mem_nhds ?_)
    dsimp [v]
    linarith only [ht]
  exact localBound.mono (fun _ h => h.trans_le (support _))

/-- Direct method for a bounded sublevel of a lower semicontinuous functional. -/
theorem minimum {K : Set Z} (closed : IsClosed K) (cv : Convex ℝ K)
    (F : Z → ℝ) {y : Z} (hy : y ∈ K) {R : ℝ}
    (bound : ∀ z ∈ K, F z ≤ F y → ‖z‖ ≤ R)
    (lower : LowerSemicontinuousOn (fun w => F (point w)) (point ⁻¹' K)) :
    ∃ z ∈ K, IsMinOn F K z := by
  let e := fun w : WeakDual ℝ Z => (InnerProductSpace.toDual ℝ Z).symm w.toStrongDual
  have onto : Function.Surjective e := by
    intro z
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Z z), ?_⟩
    exact (InnerProductSpace.toDual ℝ Z).symm_apply_apply z
  have norm (w : WeakDual ℝ Z) : ‖e w‖ = ‖w.toStrongDual‖ :=
    (InnerProductSpace.toDual ℝ Z).symm.norm_map _
  have pair (w : WeakDual ℝ Z) (y : Z) : ⟪y, e w⟫ = w y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have weakClosed : IsClosed (e ⁻¹' K) := by
    rw [← closure_subset_iff_isClosed]
    intro v hv
    obtain ⟨p, hp, proj⟩ := exists_norm_eq_iInf_of_complete_convex ⟨y, hy⟩ closed.isComplete cv (e v)
    let D := {w : WeakDual ℝ Z | w (e v - p) ≤ ⟪e v - p, p⟫}
    have hd : IsClosed D := isClosed_le (WeakDual.continuous_eval continuous_id _) continuous_const
    have incl : e ⁻¹' K ⊆ D := by
      intro w hw
      have step := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp proj (e w) hw
      rw [inner_sub_right, pair, sub_nonpos] at step
      exact step
    have eq : ‖e v - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, pair, sub_nonpos]
      exact closure_minimal incl hd hv
    have same := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm eq (sq_nonneg _))))
    exact (show e v ∈ K by rw [same]; exact hp)
  let T := (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) R) ∩ (e ⁻¹' K)
  have compact : IsCompact T := (WeakDual.isCompact_closedBall _ R).inter_right weakClosed
  have lift (z : Z) (hz : z ∈ K) (small : F z ≤ F y) : ∃ w ∈ T, e w = z := by
    obtain ⟨w, rfl⟩ := onto z
    refine ⟨w, ⟨?_, hz⟩, rfl⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← norm]
    exact bound _ hz small
  obtain ⟨w₀, hw₀, _⟩ := lift y hy le_rfl
  obtain ⟨w, hw, optimal⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨w₀, hw₀⟩ compact (lower.mono (show T ⊆ point ⁻¹' K from fun _ h => h.2))
  have compare (z : Z) (hz : z ∈ K) (small : F z ≤ F y) : F (e w) ≤ F z := by
    obtain ⟨x, hx, rfl⟩ := lift z hz small
    exact optimal hx
  have minimum : IsMinOn F K (e w) := by
    intro z hz
    rcases le_total (F z) (F y) with small | large
    · exact compare z hz small
    · exact (compare y hy le_rfl).trans large
  exact ⟨e w, hw.2, minimum⟩

/-- First variation for a symmetric quadratic with either sign. Convexity
is imposed only on the feasible set, so the implication is one-way. -/
theorem firstVariation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] W →L[ℝ] ℝ) (f : StrongDual ℝ W)
    (symm : ∀ u v, A u v = A v u) {K : Set W} (cv : Convex ℝ K) {u : W} (hu : u ∈ K)
    (minimum : IsMinOn (fun z => A z z / 2 - f z) K u) :
    ∀ v ∈ K, f (v - u) ≤ A u (v - u) := by
  intro v hv
  have h := ((A.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) u)).const_mul
    (1 / 2 : ℝ)
  have deriv := h.sub f.hasFDerivAt
  have hm : IsMinOn (fun z => (1 / 2 : ℝ) * A z z - f z) K u := by
    simpa only [div_eq_inv_mul, mul_one] using minimum
  have step := hm.isLocalMinOn.hasFDerivWithinAt_nonneg deriv.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (cv.segment_subset hu hv))
  change 0 ≤ (1 / 2 : ℝ) * (A u (v - u) + A (v - u) u) - f (v - u) at step
  rw [symm (v - u) u] at step
  linarith only [step]

end NonLocalLib.Kernel.WeakMinimum

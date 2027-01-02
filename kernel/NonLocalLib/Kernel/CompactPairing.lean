module

public import NonLocalLib.Kernel.BondCompactMinimum
public import NonLocalLib.Kernel.Lifting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two tests for compactness of a signed perturbation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedEquilibrium

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open BondMinimum Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace X]

def Vanishes (D : X →L[ℝ] X →L[ℝ] ℝ) :=
  ∀ (u v : ℕ → X) {M N : ℝ}, (∀ n, ‖u n‖ ≤ M) →
    (∀ y, Tendsto (fun n => ⟪u n,y⟫) atTop (𝓝 0)) →
    (∀ n, ‖v n‖ ≤ N) → Tendsto (fun n => D (u n) (v n)) atTop (𝓝 0)

theorem compact_of_vanishes {D : X →L[ℝ] X →L[ℝ] ℝ} (h : Vanishes D) :
    IsCompactOperator D := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    D.toLinearMap (show (0:ℝ) < 1 from zero_lt_one)).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  choose u hu he using hz
  have hn : ∀ n, ‖u n‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  obtain ⟨w,φ,hφ,hw,ht⟩ := SequenceSpan.weak_subsequence u hn
  refine ⟨D w,⟨w,by rwa [mem_closedBall,dist_zero_right],rfl⟩,φ,hφ,?_⟩
  let g (n : ℕ) := u (φ n) - w
  have h₁ (n : ℕ) : ‖g n‖ ≤ 1+1 := (norm_sub_le _ _).trans (add_le_add (hn _) hw)
  have h₂ (y : X) : Tendsto (fun n => ⟪g n,y⟫) atTop (𝓝 0) := by
    simp only [g,inner_sub_left]
    simpa only [sub_self] using (ht y).sub_const ⟪w,y⟫
  let v (n : ℕ) := (InnerProductSpace.toDual ℝ X).symm (D (g n))
  have heq (n : ℕ) : ‖v n‖ = ‖D (g n)‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map _
  have hb (n : ℕ) : ‖v n‖ ≤ ‖D‖ * (1+1) := (heq n).trans_le
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₁ n) (norm_nonneg _)))
  have hsq : Tendsto (fun n => ‖D (g n)‖ ^ 2) atTop (𝓝 0) := by
    refine (h g v h₁ h₂ hb).congr fun n => ?_
    rw [← heq,← real_inner_self_eq_norm_sq]
    exact InnerProductSpace.toDual_symm_apply.symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => ‖D (g n)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  apply hlim.congr
  intro n
  simp only [g,map_sub,Function.comp_apply,← he]
  rfl

theorem compact_through {J : X →L[ℝ] Z} (h : CompactThrough J) : IsCompactOperator J := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    J.toLinearMap (show (0:ℝ) < 1 from zero_lt_one)).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  choose u hu he using hz
  have hn : ∀ n, ‖u n‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  obtain ⟨w,φ,hφ,hw,ht⟩ := SequenceSpan.weak_subsequence u hn
  obtain ⟨q,σ,hσ,hq⟩ := h (u ∘ φ) (fun n => hn (φ n))
  have heq := identify (v:=u ∘ φ ∘ σ) (J:=J) (w:=w)
    (fun y => (ht y).comp hσ.tendsto_atTop) hq
  refine ⟨J w,⟨w,by rwa [mem_closedBall,dist_zero_right],rfl⟩,φ ∘ σ,hφ.comp hσ,?_⟩
  rw [heq] at hq
  exact hq.congr (fun n => he _)

end NonLocalLib.Kernel.SignedEquilibrium

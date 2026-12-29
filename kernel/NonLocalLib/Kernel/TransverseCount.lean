module
public import NonLocalLib.Kernel.TangentPatch
public import NonLocalLib.Kernel.BorelPieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarea on a possibly curved surface transverse to the lines
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem Tangent.disjoint_patches (h : Tangent J N) (he : ‖e‖ = 1)
    (ht : ∀ x ∈ J, ⟪N x,e⟫ ≠ 0) (hA : 1 < A) :
    ∃ C : ℕ → Set E, (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, patch (C i) N e A) ∧ ⋃ i, C i = J := by
  have hn : ⟪e,e⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq,he,one_pow]; exact one_ne_zero
  exact borel_partition h.borel ⟨e,he,hn,by simp [narrow],by simp⟩
    (fun hsub hp => patch_mono hp hsub) (fun x hx => h.patch_at hA hx (ht x hx))

theorem Tangent.transverse (h : Tangent J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (ht : ∀ x ∈ J, ⟪N x,e⟫ ≠ 0) :
    Measurable (encounters e J) ∧ total e J = weighted k e N J := by
  have hb (A : ℝ) (hA : 1 < A) : Measurable (encounters e J) ∧
      total e J ≤ ENNReal.ofReal A ^ (k+1) * weighted k e N J ∧
      weighted k e N J ≤ ENNReal.ofReal A ^ (k+1) * total e J := by
    obtain ⟨C,hm,hp,hc,heq⟩ := h.disjoint_patches he ht hA
    rw [← heq]
    exact union_bounds hd he hA hm hp hc
  exact ⟨(hb 2 one_lt_two).1,le_antisymm
    (remove_tolerance (k+1) fun A hA => (hb A hA).2.1)
    (remove_tolerance (k+1) fun A hA => (hb A hA).2.2)⟩

#print axioms Tangent.disjoint_patches
#print axioms Tangent.transverse

end NonLocalLib.Kernel.Slicing

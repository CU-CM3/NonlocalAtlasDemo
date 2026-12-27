module

public import NonLocalLib.Application.I6GradedDefinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the nodal array and dimension of the tensor elements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ} {D : Slab B E s Y}

open NonLocalLib.Kernel.Extension

theorem Base.tensor_definite (B : Base H F) (hs : s ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (hg : 0 < γ) (hM : 0 < M) {w : ℕ → F}
    (hz : B.tensor s Y γ M w = 0) {k : ℕ} (hk : k < M) : w k = 0 := by
  let a := level Y γ M
  have h (i : ℕ) (hi : i ∈ Finset.range M) :
      0 ≤ ∫ y in a i..a (i+1), B.cell s (a i) (a (i+1)) (w i) (w (i+1)) y :=
    B.cell_nneg s (level_range hY hg hM (Finset.mem_range.mp hi).le).1
      ((level_strict hY hg hM) (Nat.lt_succ_self i)).le _ _
  apply B.cell_zero hs (level_range hY hg hM hk.le).1
    ((level_strict hY hg hM) (Nat.lt_succ_self k)) (v:=w (k+1))
  exact (Finset.sum_eq_zero_iff_of_nonneg h).mp hz k (Finset.mem_range.mpr hk)

namespace Slab
variable (D : Slab B E s Y)

theorem interpolate_injective (hg : 0 < γ) (hM : 0 < M) (U : Submodule ℝ F) :
    Function.Injective (D.interpolate γ M U) := by
  intro v w he
  have h : D.lift γ M (pad U M (v-w)) = 0 :=
    show D.interpolate γ M U (v-w) = 0 by rw [map_sub,he,sub_self]
  have hn := D.norm hg hM (pad U M (v-w)) (by simp [pad])
  rw [h,norm_zero,zero_pow (by decide),eq_div_iff (constant_pos D.order).ne',zero_mul] at hn
  apply sub_eq_zero.mp
  funext i
  apply Subtype.ext
  simpa [pad,i.isLt] using B.tensor_definite D.order D.height hg hM hn.symm i.isLt

theorem product_dimension (hg : 0 < γ) (hM : 0 < M) (U : Submodule ℝ F)
    [FiniteDimensional ℝ U] :
    Module.finrank ℝ (D.product γ M U) = M * Module.finrank ℝ U := by
  rw [product,LinearMap.finrank_range_of_inj (D.interpolate_injective hg hM U)]
  simp [Module.finrank_pi_fintype]

#print axioms product_dimension
end Slab

end NonLocalLib.Application.I6.Graded

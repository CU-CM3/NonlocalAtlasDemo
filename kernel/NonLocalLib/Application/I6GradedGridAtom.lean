module

public import NonLocalLib.Application.I6GradedSnap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact representation of a single clipped ramp at a mesh node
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
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


def clip (L : ℕ → ℝ) (j k : ℕ) := L (min k j) - L j

theorem step_clip (B : Base H F) (S : Scale s Y) (hL : StrictMono L)
    (j k : ℕ) (v : F) :
    increment B S L k (fun n => clip L j n • v) =
      insert B S (L (min (k+1) j)) v - insert B S (L (min k j)) v := by
  have he : increment B S L k (fun n => clip L j n • v) =
      (insert B S (L (k+1)) - insert B S (L k))
      ((L (k+1) - L k)⁻¹ • (clip L j (k+1) • v - clip L j k • v)) := rfl
  rw [he,← sub_smul,clip,clip,sub_sub_sub_cancel_right]
  rcases lt_or_ge k j with h|h
  · rw [min_eq_left h,min_eq_left h.le,inv_smul_smul₀
      (sub_ne_zero.mpr (hL (Nat.lt_succ_self k)).ne')]
    rfl
  rw [min_eq_right (h.trans (Nat.le_succ _)),min_eq_right h,sub_self,zero_smul,smul_zero,
    map_zero,sub_self]

theorem insert_zero (B : Base H F) (S : Scale s Y) (v : F) : insert B S 0 v = 0 := by
  change atom B S 0 v = 0
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioc,atom_rep B S 0 v,Lp.coeFn_zero
    (Pair F H) 2 (measure Y)] with y hy he hz
  rw [he,hz,ramp,ite_eq_right hy.1.not_ge]
  rfl

theorem exact_clip (B : Base H F) (S : Scale s Y) (hL : StrictMono L)
    (h0 : L 0 = 0) (hj : j ≤ M) (v : F) :
    profile B S L M (fun n => clip L j n • v) = atom B S (L j) v := by
  rw [profile,LinearMap.sum_apply,Finset.sum_congr rfl
    (fun k _ => step_clip B S hL j k v)]
  have hs := Finset.sum_range_sub (fun k => insert B S (L (min k j)) v) M
  rw [hs,min_eq_right hj,Nat.zero_min,h0,insert_zero,sub_zero]
  rfl

end Cylinder

end NonLocalLib.Application.I6.Graded

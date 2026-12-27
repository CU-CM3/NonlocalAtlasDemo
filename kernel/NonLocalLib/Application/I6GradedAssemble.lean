module

public import NonLocalLib.Application.I6GradedSegments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping all segments at a point of a mesh interval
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

theorem raw_sum (B : Base H F) (s : ℝ) (hL : StrictMono L) (hi : i < n)
    (hy : y ∈ Ioc (L i) (L (i+1))) (w : ℕ → F) :
    ∑ j ∈ Finset.range n, raw B s (L j) (L (j+1)) (w j) (w (j+1)) y =
      factor s y • WithLp.toLp 2
        (Base.point (L i) (L (i+1)) y (w i) (w (i+1)) - w n,
          B.inc (Base.velocity (L i) (L (i+1)) (w i) (w (i+1)))) := by
  induction n,hi using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ,Finset.sum_eq_zero,zero_add]
    · exact raw_here B (hL (Nat.lt_succ_self i)) hy s _ _
    intro j hj
    exact raw_high B (hL (Nat.lt_succ_self j))
      ((hL.monotone (show j+1 ≤ i from Finset.mem_range.mp hj)).trans_lt hy.1) s _ _
  | succ n hn ih =>
    rw [Finset.sum_range_succ,ih,raw_low B (hL (Nat.lt_succ_self n))
      (hy.2.trans (hL.monotone hn)),← smul_add]
    congr 1
    apply WithLp.ofLp_injective 2
    ext <;> simp

theorem profile_rep (B : Base H F) (S : Scale s Y) (hL : StrictMono L)
    (hi : i < n) (hw : w n = 0) :
    ∀ᵐ y ∂measure Y, y ∈ Ioc (L i) (L (i+1)) →
      profile B S L n w y = factor s y • WithLp.toLp 2
        (Base.point (L i) (L (i+1)) y (w i) (w (i+1)),
          B.inc (Base.velocity (L i) (L (i+1)) (w i) (w (i+1)))) := by
  let f := fun j => increment B S L j w
  have h := Lp.coeFn_finsetSum (Finset.range n) f
  filter_upwards [h,ae_all_iff.mpr (increment_rep B S L w)] with y he hf hy
  rw [profile,LinearMap.sum_apply]
  change (∑ j ∈ Finset.range n, f j) y = _
  rw [he,Finset.sum_apply]
  refine (Finset.sum_congr rfl (fun j _ => hf j)).trans ?_
  rw [raw_sum B s hL hi hy,hw,sub_zero]

end Cylinder

end NonLocalLib.Application.I6.Graded

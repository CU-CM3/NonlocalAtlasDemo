module

public import NonLocalLib.Application.I6GradedBottom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise linear arrays and the exact bottom trace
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

def difference (L : ℕ → ℝ) (i : ℕ) : (ℕ → F) →ₗ[ℝ] F where
  toFun w := Base.velocity (L i) (L (i+1)) (w i) (w (i+1))
  map_add' w u := by simp only [Base.velocity,Pi.add_apply,add_sub_add_comm,smul_add]
  map_smul' r w := by simp only [Base.velocity,Pi.smul_apply,RingHom.id_apply,smul_sub,smul_comm r]

def increment (B : Base H F) (S : Scale s Y) (L : ℕ → ℝ) (i : ℕ) :=
  ((insert B S (L (i+1))) - (insert B S (L i))).comp (difference L i)

def profile (B : Base H F) (S : Scale s Y) (L : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, increment B S L i

theorem endpoint (hab : a < b) (v w : F) :
    (a-b) • Base.velocity a b v w = v-w := by
  rw [Base.velocity,← neg_sub b a,neg_smul,smul_inv_smul₀ (sub_ne_zero.mpr hab.ne'),neg_sub]

variable [CompleteSpace H] [CompleteSpace F]

theorem bottom_increment (B : Base H F) (S : Scale s Y) (hL : StrictMono L)
    (ha : L i ∈ Icc (0:ℝ) Y) (hb : L (i+1) ∈ Icc (0:ℝ) Y) (w : ℕ → F) :
    bottom S (increment B S L i w) = B.inc (w i) - B.inc (w (i+1)) := by
  let v := Base.velocity (L i) (L (i+1)) (w i) (w (i+1))
  change bottom S (atom B S (L (i+1)) v - atom B S (L i) v) = _
  rw [map_sub,bottom_atom B S hb,bottom_atom B S ha,← sub_smul,neg_sub_neg,← map_smul,
    endpoint (hL (Nat.lt_succ_self i)),map_sub]

theorem bottom_profile (B : Base H F) (S : Scale s Y)
    (hg : 0 < γ) (hM : 0 < M) (hw : w M = 0) :
    bottom S (profile B S (level Y γ M) M w) = B.inc (w 0) := by
  rw [profile,LinearMap.sum_apply,map_sum]
  have he (i : ℕ) (hi : i ∈ Finset.range M) :=
    bottom_increment B S (level_strict S.height hg hM)
      (level_range S.height hg hM (Finset.mem_range.mp hi).le)
      (level_range S.height hg hM (Finset.mem_range.mp hi)) w
  rw [Finset.sum_congr rfl he]
  simpa only [hw,map_zero,sub_zero] using
    (Finset.sum_range_sub' (fun i => B.inc (w i)) M)

end Cylinder

end NonLocalLib.Application.I6.Graded

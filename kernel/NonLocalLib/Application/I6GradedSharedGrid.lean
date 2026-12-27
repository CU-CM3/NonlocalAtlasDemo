module

public import NonLocalLib.Application.I6GradedFiniteModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous finite grid approximation of arbitrary finite sums of modal ramps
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


def refinable (B : Base H F) (S : Scale s Y) : Submodule ℝ (Space F H Y) where
  carrier := {x | ∃ f : ℕ → Space F H Y, Tendsto f atTop (𝓝 x) ∧ ∀ n, f n ∈ placed B S (n+1)}
  zero_mem' := ⟨fun _ => 0,tendsto_const_nhds,fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,h⟩ ⟨g,hg,h'⟩
    exact ⟨_,hf.add hg,fun n => Submodule.add_mem _ (h n) (h' n)⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,h⟩
    exact ⟨_,(tendsto_const_nhds (x:=c)).smul hf,fun n => Submodule.smul_mem _ c (h n)⟩

theorem node_atom (B : Base H F) (S : Scale s Y) (hM : 0 < M) (hj : j ≤ M) (i : ℕ) :
    atom B S (level Y 1 M j) (B.mode i) ∈ placed B S M := by
  let L := level Y 1 M
  refine ⟨_,?_,exact_clip B S (level_strict S.height one_pos hM)
    (level_zero one_pos Y M) hj (B.mode i)⟩
  refine ⟨{i},fun _ => clip L j,fun _ _ => ?_,?_⟩
  · simp [clip,min_eq_right hj]
  funext k
  simp [Base.assembly,Base.series,L]

theorem approximate (B : Base H F) (S : Scale s Y) :
    Submodule.span ℝ (generators B S) ≤ refinable B S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,i,rfl⟩
  refine ⟨_,atom_tendsto B S (B.mode i) hr.2 (fun n =>
    (snapped_interval S.height hr.1 n).2.trans hr.2) (snap_limit S.height hr.1),?_⟩
  intro n
  exact node_atom B S (Nat.succ_pos n) (slot_le S.height hr.2 _) i

end Cylinder

end NonLocalLib.Application.I6.Graded

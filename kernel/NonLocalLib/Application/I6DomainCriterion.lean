module

public import NonLocalLib.Application.I6MatrixRange
public import NonLocalLib.Application.I6FifthDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · What the elliptic estimate still needs on a general base

An L² vector invisible to every load with an H² Dirichlet representative is the exact obstruction to the regularity step under (3.3). An obstruction forces a missing eigenmode. This is not a claim that any particular error estimate fails.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Form
variable (D : Form T B A) [CompleteSpace F]

def completeTests : Prop :=
  ∀ z : Lp ℝ 2 (baseVol T), (∀ x : Lp ℝ 2 (baseVol T),
    (∃ v : F, v ∈ D.strong ∧ ∀ w, ⟪v,w⟫ = ⟪x,B.inc w⟫) → ⟪x,z⟫ = 0) → z = 0

theorem weak_iff (x : Lp ℝ 2 (baseVol T)) :
    (∃ v : F, v ∈ D.strong ∧ ∀ w, ⟪v,w⟫ = ⟪x,B.inc w⟫) ↔ x ∈ D.loads := by
  constructor
  · rintro ⟨v,hv,h⟩
    have eq : B.inc.adjoint x = v :=
      ext_inner_right ℝ (fun w => (B.inc.adjoint_inner_left w x).trans (h w).symm)
    change B.inc.adjoint x ∈ D.strong
    rwa [eq]
  exact fun hx => ⟨_,hx,fun w => B.inc.adjoint_inner_left w x⟩

theorem dual : D.completeTests ↔ Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  unfold completeTests
  simp_rw [D.weak_iff]
  rfl

theorem modes_dense (hm : ∀ i, B.mode i ∈ D.strong) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  refine (D.source_dense hm).mono ?_
  rintro _ ⟨u,⟨hu,hr⟩,rfl⟩
  change B.inc.adjoint (Function.invFun B.inc.adjoint u) ∈ D.strong
  rwa [Function.invFun_eq hr]

theorem no_missing_modes (he : Elliptic D) :
    D.completeTests ↔ (∀ i, B.mode i ∈ D.strong) :=
  D.dual.trans ⟨D.mode_strong he,D.modes_dense⟩

-- claim: I6-t5-3@1
/-- Under (3.3) a mode outside the strong domain exists exactly when
a nonzero L² vector annihilates all Dirichlet loads with a strong
solution. No obstruction is asserted for a particular domain. -/
theorem invisible (he : Elliptic D) :
    (∃ z : Lp ℝ 2 (baseVol T), z ≠ 0 ∧ ∀ x : Lp ℝ 2 (baseVol T),
      (∃ v : F, v ∈ D.strong ∧ ∀ w, ⟪v,w⟫ = ⟪x,B.inc w⟫) → ⟪x,z⟫ = 0) ↔
      ∃ i, B.mode i ∉ D.strong := by
  rw [← not_forall,← D.no_missing_modes he,completeTests]
  push Not
  exact exists_congr fun _ => and_comm

#print axioms invisible

end Form

end NonLocalLib.Application.I6.Graded.Fifth

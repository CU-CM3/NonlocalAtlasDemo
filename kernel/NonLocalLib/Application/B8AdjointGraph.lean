module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · the graph relation and its orthogonal complement
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open ContinuousLinearMap

variable {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}

open NonLocalLib.Kernel

abbrev Product (H Y : Type*) [NormedAddCommGroup H] [NormedAddCommGroup Y] :=
  WithLp 2 (H × Y)

variable (G : Submodule ℝ (Product H Y))

def first : Gᗮ →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H Y).comp Gᗮ.subtypeL

def second : Gᗮ →L[ℝ] Y :=
  (WithLp.sndL 2 ℝ H Y).comp Gᗮ.subtypeL

omit [CompleteSpace H] [CompleteSpace Y] in
theorem pythagoras (w : Gᗮ) : ‖w‖^2 = ‖first G w‖^2 + ‖second G w‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 w.val

omit [CompleteSpace H] [CompleteSpace Y] in
theorem ortho {x : H} {y : Y} (h : WithLp.toLp 2 (x,y) ∈ G) (w : Gᗮ) :
    ⟪x,first G w⟫ + ⟪y,second G w⟫ = 0 := by
  have he := (G.mem_orthogonal _).mp w.property _ h
  rw [WithLp.prod_inner_apply] at he
  exact he

theorem recover (hg : IsClosed (G : Set (Product H Y))) {x : H} {y : Y}
    (h : WithLp.toLp 2 (x,y) ∈ G) (p : H) (q : Y)
    (ht : ∀ w : Gᗮ, ⟪q,second G w⟫ = ⟪y,second G w⟫ - ⟪p,first G w⟫) :
    WithLp.toLp 2 (x+p,q) ∈ G := by
  let _ : CompleteSpace G := hg.isComplete.completeSpace_coe
  rw [← G.orthogonal_orthogonal]
  apply (Gᗮ.mem_orthogonal' _).mpr
  intro w hw
  rw [WithLp.prod_inner_apply]
  let a : Gᗮ := ⟨w,hw⟩
  change ⟪x+p,first G a⟫ + ⟪q,second G a⟫ = 0
  rw [ht a,inner_add_left]
  linarith only [ortho G h a]

end NonLocalLib.Application.B8.Adjoint

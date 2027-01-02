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
# B8 · a Gårding inequality for the two components of a closed subspace
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open ContinuousLinearMap

variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}

theorem local_gram (P : V →L[ℝ] H) (T : ℝ) : Local (lift T (gram P)) := by
  intro L u
  apply Lp.ext
  filter_upwards [lift_ae (gram P) (weight L u),weight_ae L u,
    weight_ae L (lift T (gram P) u),lift_ae (gram P) u] with t ha hb hc hd
  rw [ha,hb,hc,hd,map_smul]

omit [CompleteSpace Y] in
theorem coercive (J : V →L[ℝ] Y) (P : V →L[ℝ] H)
    (hs : ∀ z, ‖z‖^2 = ‖P z‖^2 + ‖J z‖^2) (T : ℝ) :
    Garding J (lift T (gram P)) 1 1 := by
  intro u
  rw [one_mul,one_mul,gram_paths,real_inner_self_eq_norm_sq,sub_le_iff_le_add]
  apply le_of_eq
  rw [← (norm_sq_int u).2,← (norm_sq_int (lift T J u)).2,← (norm_sq_int (lift T P u)).2,
    ← integral_add (norm_sq_int _).1 (norm_sq_int _).1]
  apply integral_congr_ae
  filter_upwards [lift_ae P u,lift_ae J u] with t hp hj
  rw [hp,hj,hs]

end NonLocalLib.Application.B8.Adjoint

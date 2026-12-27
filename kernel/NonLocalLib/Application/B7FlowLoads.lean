module

public import NonLocalLib.Application.B7FlowProblem
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Transport of square-integrable forcing and derivatives by the Riesz isometry
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}

variable {u d : Paths T V} {x : H}


theorem transport {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (e : Y → Z) (he : Continuous e) (hn : ∀ y, ‖e y‖ = ‖y‖) (y : Paths T Y) :
    ∃ z : Paths T Z, ‖z‖ = ‖y‖ ∧ ∀ᵐ t ∂clock T, z t = e (y t) := by
  have hm : MemLp (fun t => e (y t)) 2 (clock T) :=
    (Lp.memLp y).mono (he.comp_stronglyMeasurable (Lp.stronglyMeasurable y)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (hn _).le)
  refine ⟨hm.toLp _,?_,hm.coeFn_toLp⟩
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [hm.coeFn_toLp] with t ht <;> rw [ht,hn]

theorem forcing (f : Paths T (StrongDual ℝ V)) :
    ∃ g : Paths T V, ‖g‖ = ‖f‖ ∧ ∀ᵐ t ∂clock T, ∀ v : V, ⟪g t,v⟫ = (f t) v := by
  let e := (InnerProductSpace.toDual ℝ V).symm
  obtain ⟨g,hg,he⟩ := transport e e.continuous e.norm_map f
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with t ht v
  rw [ht]
  exact InnerProductSpace.toDual_symm_apply

theorem derivative (ht : 0 < T) (hj : Function.Injective J) (hx : x ∈ closure (range J))
    (hu : Primitive J x u d) :
    ∃ a : Paths T (StrongDual ℝ V), Weak J x u (fun t v => a t v) ∧ ‖a‖ = ‖d‖ := by
  let e := InnerProductSpace.toDual ℝ V
  obtain ⟨a,ha,he⟩ := transport e e.continuous e.norm_map d
  refine ⟨a,(weak_iff ht hj hx ?_).mpr hu,ha⟩
  intro v
  filter_upwards [he] with t ht'
  rw [ht',real_inner_comm]
  exact InnerProductSpace.toDual_apply_apply

end NonLocalLib.Application.B7.Flow

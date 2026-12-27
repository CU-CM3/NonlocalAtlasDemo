module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundedness and functoriality for weak limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℕ → E} {x : E}

def WeakLimit (z : ℕ → E) (x : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, Tendsto (fun i => L (z i)) atTop (𝓝 (L x))

theorem WeakLimit.map (h : WeakLimit z x) (T : E →L[ℝ] F) :
    WeakLimit (fun i => T (z i)) (T x) := fun L => h (L.comp T)

theorem WeakLimit.diff (h : WeakLimit z x) :
    WeakLimit (fun i => z i - x) 0 := by
  intro L
  simpa only [map_sub,sub_self,map_zero] using (h L).sub (tendsto_const_nhds (x:=L x))

theorem WeakLimit.bound (h : WeakLimit z x) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, ‖z i‖ ≤ B := by
  let D := NormedSpace.inclusionInDoubleDualLi (E:=E) ℝ
  have hb : ∀ v : StrongDual ℝ E, ∃ C : ℝ, ∀ i, ‖D (z i) v‖ ≤ C := by
    intro v
    obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ (h v)).exists_norm_le
    exact ⟨C,fun i => hC _ (mem_range_self i)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=fun i => D (z i)) hb
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left ..),fun i => ?_⟩
  rw [← D.norm_map]
  exact (hC i).trans (le_max_right ..)

end NonLocalLib.Application.C13.Compact

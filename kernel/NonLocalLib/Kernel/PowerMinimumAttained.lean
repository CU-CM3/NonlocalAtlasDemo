module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumNested
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Attainment by nested sublevels in real Lp
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [Fact (1 ≤ ENNReal.ofReal p)]


theorem attained (hp : 1 < p)
    (A : Set (Values μ p)) (E : Values μ p → ℝ) (ha : A.Nonempty)
    (hl : BddBelow (E '' A))
    (hb : ∀ b, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ A, E x ≤ b → ‖x‖^p ≤ B)
    (hc : ∀ b, Convex ℝ {x | x ∈ A ∧ E x ≤ b})
    (hcl : ∀ b, IsClosed {x | x ∈ A ∧ E x ≤ b}) :
    ∃ x ∈ A, ∀ y ∈ A, E x ≤ E y := by
  let α := sInf (E '' A)
  let S := fun n : ℕ => {x | x ∈ A ∧ E x ≤ α + step n}
  have hne : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt (ha.image E)
      (lt_add_of_pos_right _ (step_pos n))
    exact ⟨x,hx,h.le⟩
  have hm : Antitone S := by
    intro m n h x hx
    refine ⟨hx.1,hx.2.trans (add_le_add_right ?_ _)⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨B,hB,h⟩ := hb (α + step 0)
  have hu : ∀ n, ∀ x ∈ S n, ‖x‖^p ≤ B :=
    fun n x hx => h x hx.1 (hm (Nat.zero_le n) hx).2
  obtain ⟨x,hx⟩ := nested hp hB S hne hu hm (fun _ => hc _) (fun _ => hcl _)
  refine ⟨x,(hx 0).1,fun y hy => le_trans ?_ (csInf_le hl (mem_image_of_mem E hy))⟩
  by_contra! hlt
  obtain ⟨n,hn⟩ := (step_small (sub_pos.mpr hlt)).exists
  change step n < E x - α at hn
  have hxn : E x ≤ α + step n := (hx n).2
  linarith only [hn,hxn]

end NonLocalLib.Kernel.PowerMinimum

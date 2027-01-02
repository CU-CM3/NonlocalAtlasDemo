module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Binary
public import NonLocalLib.Application.G7Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A dense sample gives paths to the pinned vertices
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

variable {n : ℕ} (z : Fin n → UnitAddCircle) {h : ℝ}

theorem near_step (hh : 0 < h) (ht : h ≤ 1) (i : ℕ)
    {j l : Fin n} (hj : j ∈ window z h (i+1)) (hl : l ∈ window z h i) :
    1 ≤ link h (z j) (z l) := by
  apply strong hh
  have hl' := distance z hl
  rw [dist_comm] at hl'
  linarith only [distance z hj,hl',adjacent hh ht i,hh,
    dist_triangle (z j) (node h (i+1)) (node h i),
    dist_triangle (z j) (node h i) (z l)]

theorem near_center (hh : 0 < h) {x : UnitAddCircle} {i : ℕ}
    (hi : dist x (node h i) ≤ h/4) {l : Fin n} (hl : l ∈ window z h i) :
    1 ≤ link h x (z l) := by
  apply strong hh
  have he := distance z hl
  rw [dist_comm] at he
  linarith [dist_triangle x (node h i) (z l)]

theorem joins (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h) :
    anchored z h := by
  let p := posn z
  let R : Vert n → Vert n → Prop := fun x y => 0 < link h (p x) (p y)
  have path (i : ℕ) (hi : i < count h) (l : Fin n) (hl : l ∈ window z h i) :
      Relation.ReflTransGen R (.inr l) (.inl false) := by
    induction i generalizing l with
    | zero =>
      apply Relation.ReflTransGen.single
      change 0 < link h (z l) (loc false)
      have hc : loc false = node h 0 := by simp [loc,node]
      rw [hc]
      exact zero_lt_one.trans_le (strong hh (by linarith [distance z hl]))
    | succ i ih =>
      have hi' : i < count h := Nat.lt_of_succ_lt hi
      obtain ⟨j,hj⟩ := nonempty z hn hh hp hi'
      have hr : R (.inr l) (.inr j) := by
        change 0 < link h (z l) (z j)
        exact zero_lt_one.trans_le (near_step z hh ht i hl hj)
      exact (ih hi' j hj).head hr
  intro x _
  obtain ⟨i,hi,he⟩ := covering hh ht (p x)
  obtain ⟨l,hl⟩ := nonempty z hn hh hp hi
  have hr : R x (.inr l) := by
    change 0 < link h (p x) (z l)
    exact zero_lt_one.trans_le (near_center z hh he hl)
  refine ⟨.inl false,⟨false,rfl⟩,?_⟩
  change Relation.ReflTransGen R x (.inl false)
  exact (path i hi l hl).head hr

theorem label_near (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (x : UnitAddCircle) : ∃ i, dist (z i) x ≤ h := by
  obtain ⟨i,hi,he⟩ := covering hh ht x
  obtain ⟨l,hl⟩ := nonempty z hn hh hp hi
  rw [dist_comm] at he
  exact ⟨l,by linarith [distance z hl,dist_triangle (z l) (node h i) x]⟩

end NonLocalLib.Application.G7.Endpoint

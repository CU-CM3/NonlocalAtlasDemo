module

public import NonLocalLib.Kernel.CornerValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Agreement of local affine interpolants

There are two shared edges at each level. Agreement holds also at the
endpoints where additional cells can meet.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {n : ℕ} {c l : Cell n} {p : Plane}

def levelIndex (c : Cell n) : Fin (n+1) := ⟨depth c,Nat.lt_succ_of_le (depth_le c)⟩

def edgeValue (a : Node n → ℝ) (i : Fin (n+1)) (p : Plane) :=
  (p 0 * a (leftNode i) + p 1 * a (rightNode i)) / scale i.val

theorem edge_outer (a : Node n → ℝ) (hp : p ∈ region c) (he : p 0+p 1 = radius c) :
    localValue a c p = edgeValue a (levelIndex c) p := by
  rcases c with _ | ⟨i,b⟩
  · change p 0+p 1 = scale n at he
    change _ = edgeValue a (Fin.last n) p
    rw [localValue,edgeValue,Fin.val_last,show scale n-p 0-p 1 = 0 by linarith]
    ring
  change _ = edgeValue a i.castSucc p
  change p 0+p 1 = scale i.val at he
  cases b
  · rw [localValue,edgeValue,Fin.val_castSucc,show scale i.val-p 0-p 1 = 0 by linarith,
      show 2*p 0+p 1-scale i.val = p 0 by linarith]
    ring
  change 0 ≤ p 0 ∧ scale i.val/2 ≤ p 0+p 1 ∧ 2*p 0+p 1 ≤ scale i.val at hp
  rw [localValue,edgeValue,Fin.val_castSucc,show p 0 = 0 by linarith [hp.1,hp.2.2],
    show p 1 = scale i.val by linarith [hp.1,hp.2.2]]
  ring

theorem edge_inner (a : Node n → ℝ) {i : Fin n} {b : Bool}
    (hp : p ∈ region (some (i,b))) (he : p 0+p 1 = scale i.val/2) :
    localValue a (some (i,b)) p = edgeValue a i.succ p := by
  rw [edgeValue,Fin.val_succ,scale_succ]
  cases b
  · change 0 ≤ p 1 ∧ scale i.val ≤ 2*p 0+p 1 ∧ p 0+p 1 ≤ scale i.val at hp
    rw [localValue,show p 1 = 0 by linarith [hp.1,hp.2.1],
      show p 0 = scale i.val/2 by linarith [hp.1,hp.2.1]]
    ring
  rw [localValue,show 2*(p 0+p 1)-scale i.val = 0 by linarith,
    show scale i.val-2*p 0-p 1 = p 1 by linarith]
  ring

theorem scale_injective : Function.Injective scale := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((half_lt_self (scale_pos i)).not_ge (e.le.trans (scale_strict h)))
  · exact h
  exact False.elim ((half_lt_self (scale_pos j)).not_ge (e.ge.trans (scale_strict h)))

theorem edge_earlier (a : Node n → ℝ) (h : depth c < depth l)
    (hp : p ∈ region c) (hq : p ∈ region l) : localValue a c p = localValue a l p := by
  have hl := shell_lower (shell_before h) hp
  have hu : p 0+p 1 ≤ radius l := (inside_tip hq).2.2
  have hs : radius l ≤ radius c/2 := scale_strict h
  have he := le_antisymm hu (hs.trans hl)
  rw [edge_outer a hq he]
  rcases c with _ | ⟨i,b⟩
  · exact False.elim (h.not_ge (depth_le _))
  have ei : levelIndex l = i.succ :=
    Fin.ext (scale_injective (show scale (depth l) = scale (i.val+1) by
      rw [scale_succ]; exact le_antisymm hs (hl.trans hu)))
  rw [ei]
  exact edge_inner a hp (le_antisymm (hu.trans hs) hl)

theorem edge_cross (a : Node n → ℝ) (i : Fin n)
    (hp : p ∈ region (some (i,false))) (hq : p ∈ region (some (i,true))) :
    localValue a (some (i,false)) p = localValue a (some (i,true)) p := by
  have he : 2*p 0 + p 1 = scale i.val := le_antisymm hq.2.2 hp.2.1
  rw [localValue,localValue,show p 1 = scale i.val-2*p 0 by linarith]
  ring

theorem agreement (a : Node n → ℝ) (hp : p ∈ region c) (hq : p ∈ region l) :
    localValue a c p = localValue a l p := by
  rcases lt_trichotomy (depth c) (depth l) with h|h|h
  · exact edge_earlier a h hp hq
  · rcases c with _ | ⟨i,f⟩ <;> rcases l with _ | ⟨j,g⟩
    · rfl
    · exact False.elim (j.isLt.ne h.symm)
    · exact False.elim (i.isLt.ne h)
    have eq : i = j := Fin.ext h
    subst j
    cases f <;> cases g
    · rfl
    · exact edge_cross a i hp hq
    · exact (edge_cross a i hq hp).symm
    rfl
  exact (edge_earlier a h hq hp).symm

#print axioms agreement

end NonLocalLib.Kernel.Corner

module

public import NonLocalLib.Kernel.CornerPlanes
public import NonLocalLib.Kernel.CornerPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Shared edges agree as sets, with opposite inward normals

The inclined join inside one layer and the diagonal between consecutive
layers are the only possibilities. The last join uses the tip triangle.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Slicing

variable {n : ℕ}

def sides (c : Cell n) : Walls (region c) (Fin 3) := walls (kind c) (radius_pos c)

def Opposite (a b : Side n) :=
  (sides b.1).normal b.2 = -(sides a.1).normal a.2 ∧
  (sides b.1).offset b.2 = -(sides a.1).offset a.2 ∧
  (sides b.1).face b.2 = (sides a.1).face a.2

theorem Opposite.symm {a b : Side n} (h : Opposite a b) : Opposite b a := by
  unfold Opposite at h ⊢
  rw [h.1,h.2.1,h.2.2,neg_neg,neg_neg]
  exact ⟨rfl,rfl,rfl⟩

theorem inclined (i : Fin n) :
    Opposite (some (i,false),1) (some (i,true),2) := by
  let r := scale i.val
  have hr : 0 < r := scale_pos _
  change (walls .innerRing hr).normal 2 = -(walls .outer hr).normal 1 ∧
    (walls .innerRing hr).offset 2 = -(walls .outer hr).offset 1 ∧
    (walls .innerRing hr).face 2 = (walls .outer hr).face 1
  refine ⟨by simp [walls,raw],by simp [walls,raw,shift],?_⟩
  ext p
  rw [face_iff,face_iff]
  simp [raw,tile,shift,inner_neg_left,dot_pt]
  constructor <;> rintro ⟨⟨h₀,h₁,h₂⟩,e⟩ <;>
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩

theorem join_face (j : Shape) {r : ℝ} (hr : 0 < r) (hj : j = .tip ∨ j = .outer) :
    (walls j (half_pos hr)).normal 2 = -(walls .innerRing hr).normal 1 ∧
    (walls j (half_pos hr)).offset 2 = -(walls .innerRing hr).offset 1 ∧
    (walls j (half_pos hr)).face 2 = (walls .innerRing hr).face 1 := by
  rcases hj with rfl|rfl
  all_goals
    refine ⟨by simp [walls,raw],by simp [walls,raw,shift],?_⟩
    ext p
    rw [face_iff,face_iff]
    simp [raw,tile,shift,inner_neg_left,dot_pt]
    constructor <;> rintro ⟨⟨h₀,h₁,h₂⟩,e⟩ <;>
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩

theorem diagonal (i : Fin n) : Opposite (some (i,true),1) (front i.succ,2) := by
  have hr : radius (front i.succ) = scale i.val/2 := by
    rw [radius,front_index,Fin.val_succ,scale_succ]
  let j := kind (front i.succ)
  let A := walls .innerRing (scale_pos i.val)
  have hv (r : ℝ) (hp : 0 < r) (e : r = scale i.val/2) :
      (walls j hp).normal 2 = -A.normal 1 ∧ (walls j hp).offset 2 = -A.offset 1 ∧
      (walls j hp).face 2 = A.face 1 := by
    subst r
    exact join_face _ (scale_pos i.val) (front_kind i.succ)
  exact hv _ (radius_pos (front i.succ)) hr

theorem meets_previous (i : Fin (n+1)) (h : previous i ≠ (front i,2)) :
    Opposite (front i,2) (previous i) := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  rw [prev_succ]
  exact fun _ => (diagonal j).symm

theorem matched (a : Side n) (h : partner a ≠ a) : Opposite a (partner a) := by
  rcases a with ⟨c,k⟩
  fin_cases k
  · exact False.elim (h rfl)
  · rcases c with _|⟨i,b⟩
    · exact False.elim (h rfl)
    cases b
    · exact inclined i
    exact diagonal i
  rcases c with _|⟨i,b⟩
  · have e := meets_previous (Fin.last n)
    rw [front_last] at e
    exact e h
  cases b
  · have e := meets_previous i.castSucc
    rw [front_cast] at e
    exact e h
  exact (inclined i).symm

def matching (n : ℕ) : Walls.Matching (sides (n:=n)) where
  mate := paired.toPerm
  twice := paired
  pair a h := by
    obtain ⟨hn,ho,hf⟩ := matched a h
    exact ⟨hn,ho,hf.symm⟩

#print axioms matched
#print axioms matching

end NonLocalLib.Kernel.Corner

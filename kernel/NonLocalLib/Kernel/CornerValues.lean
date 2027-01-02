module

public import NonLocalLib.Kernel.CornerVertices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local affine interpolation on the three triangle shapes

On each cell the values are combined with nonnegative barycentric weights
whose sum equals the local scale, followed by division by that scale.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {n : ℕ}

/-- Affine interpolation of arbitrary scalar nodal data on a single cell. -/
def localValue (a : Node n → ℝ) : Cell n → Plane → ℝ
  | none,p => ((scale n-p 0-p 1)*a none + p 0*a (leftNode (Fin.last n)) +
      p 1*a (rightNode (Fin.last n))) / scale n
  | some (i,false),p => ((2*p 0+p 1-scale i.val)*a (leftNode i.castSucc) +
      p 1*a (rightNode i.castSucc) + 2*(scale i.val-p 0-p 1)*a (leftNode i.succ)) / scale i.val
  | some (i,true),p => (2*p 0*a (leftNode i.succ) +
      (2*(p 0+p 1)-scale i.val)*a (rightNode i.castSucc) +
      2*(scale i.val-2*p 0-p 1)*a (rightNode i.succ)) / scale i.val

theorem local_continuous (a : Node n → ℝ) (c : Cell n) : Continuous (localValue a c) := by
  rcases c with _ | ⟨i,b⟩
  · change Continuous (fun p : Plane => ((scale n-p 0-p 1)*a none +
      p 0*a (leftNode (Fin.last n)) + p 1*a (rightNode (Fin.last n))) / scale n)
    fun_prop
  cases b <;> unfold localValue <;> fun_prop

theorem local_affine (a : Node n → ℝ) (c : Cell n) (p q : Plane) (t : ℝ) :
    localValue a c ((1-t) • p + t • q) = (1-t)*localValue a c p + t*localValue a c q := by
  rcases c with _ | ⟨i,b⟩
  · simp only [localValue,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  cases b <;> simp only [localValue,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem mix_bounds {x y z u v w R : ℝ} (hr : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (he : x+y+z = R) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    (x*u+y*v+z*w)/R ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg (add_nonneg (mul_nonneg hx hu.1)
    (mul_nonneg hy hv.1)) (mul_nonneg hz hw.1)) hr.le,(div_le_one hr).mpr ?_⟩
  exact (add_le_add (add_le_add (mul_le_of_le_one_right hx hu.2)
    (mul_le_of_le_one_right hy hv.2)) (mul_le_of_le_one_right hz hw.2)).trans_eq he

theorem local_bounded {a : Node n → ℝ} (ha : ∀ v, a v ∈ Icc (0:ℝ) 1)
    {c : Cell n} {p : Plane} (hp : p ∈ region c) : localValue a c p ∈ Icc (0:ℝ) 1 := by
  rcases c with _ | ⟨i,b⟩
  · change 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ scale n at hp
    obtain ⟨hx,hy,h⟩ := hp
    simp only [localValue]
    apply mix_bounds (scale_pos n) _ _ _ _ (ha _) (ha _) (ha _) <;> linarith
  cases b <;> simp only [region,tile,kind,radius,depth,mem_ofPred_eq,localValue] at hp ⊢
  all_goals
    obtain ⟨hx,hy,h⟩ := hp
    apply mix_bounds (scale_pos i.val) _ _ _ _ (ha _) (ha _) (ha _) <;> linarith

theorem local_vertex (a : Node n → ℝ) {c : Cell n} {v : Node n} (hv : v ∈ vertices c) :
    localValue a c (location v) = a v := by
  rcases c with _ | ⟨i,b⟩
  · have hr := scale_pos n
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [localValue,leftNode,rightNode,location,
      Fin.val_last,pt_x,pt_y] <;> field_simp <;> ring
  have hr := scale_pos i.val
  cases b <;> simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hv
  all_goals
    rcases hv with rfl | rfl | rfl <;> simp only [localValue,leftNode,rightNode,location,
      Fin.val_castSucc,Fin.val_succ,scale_succ,pt_x,pt_y] <;> field_simp <;> ring

theorem local_zero {a : Node n → ℝ} {c : Cell n} (ha : ∀ v ∈ vertices c, a v = 0)
    (p : Plane) : localValue a c p = 0 := by
  rcases c with _ | ⟨i,b⟩
  · simp only [vertices,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at ha
    simp [localValue,ha.1,ha.2.1,ha.2.2]
  cases b <;> simp only [vertices,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at ha <;>
    simp [localValue,ha.1,ha.2.1,ha.2.2]

#print axioms local_affine
#print axioms local_vertex

end NonLocalLib.Kernel.Corner

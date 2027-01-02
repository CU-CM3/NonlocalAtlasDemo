module

public import NonLocalLib.Kernel.CornerTriangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dyadic subdivisions of a fixed right triangle

At depth n there is one tip and two cells for each earlier level.
The axes carry all vertices. Neighboring cells have scales within a
factor two even though the largest and smallest scales differ by 2^n.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Shape

def scale (k : ℕ) := (1/2:ℝ)^k

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

@[simp] theorem scale_zero : scale 0 = 1 := by simp [scale]

theorem scale_succ (k : ℕ) : scale (k+1) = scale k / 2 := by
  rw [scale,pow_succ,scale]
  ring

theorem scale_anti {i j : ℕ} (h : i ≤ j) : scale j ≤ scale i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem scale_strict {i j : ℕ} (h : i < j) : scale j ≤ scale i / 2 :=
  (scale_anti (Nat.succ_le_of_lt h)).trans_eq (scale_succ i)

abbrev Cell (n : ℕ) := Option (Fin n × Bool)
abbrev Node (n : ℕ) := Option (Fin (n+1) × Bool)

variable {n : ℕ}

def depth : Cell n → ℕ
  | none => n
  | some (i,_) => i.val

def kind : Cell n → Shape
  | none => tip
  | some (_,false) => outer
  | some (_,true) => innerRing

def radius (c : Cell n) := scale (depth c)
def region (c : Cell n) := tile (kind c) (radius c)

theorem radius_pos (c : Cell n) : 0 < radius c := scale_pos _

theorem depth_le (c : Cell n) : depth c ≤ n := by
  rcases c with _ | ⟨i,f⟩
  · exact le_rfl
  exact i.isLt.le

theorem radius_between (c : Cell n) : scale n ≤ radius c ∧ radius c ≤ 1 :=
  ⟨scale_anti (depth_le c),(scale_anti (Nat.zero_le (depth c))).trans_eq scale_zero⟩

theorem shell_before {c l : Cell n} (h : depth c < depth l) :
    kind c ≠ tip := by
  rcases c with _ | ⟨i,f⟩
  · exact False.elim (h.not_ge (depth_le _))
  cases f <;> simp [kind]

theorem inside_unit {c : Cell n} {p : Plane} (hp : p ∈ region c) : p ∈ tile tip 1 := by
  obtain ⟨a,b,e⟩ := inside_tip hp
  exact ⟨a,b,e.trans (radius_between c).2⟩

theorem covering {p : Plane} (hp : p ∈ tile tip 1) (n : ℕ) :
    p ∈ tile tip (scale n) ∨ ∃ i < n,
      p ∈ tile outer (scale i) ∨ p ∈ tile innerRing (scale i) := by
  induction n with
  | zero => exact Or.inl (by rwa [scale_zero])
  | succ n ih =>
    rcases ih with h|⟨i,h,e⟩
    · rw [scale_succ]
      exact (shell_cover h).imp_right fun g => ⟨n,Nat.lt_succ_self _,g⟩
    exact Or.inr ⟨i,Nat.lt_succ_of_lt h,e⟩

theorem union_eq (n : ℕ) : (⋃ c : Cell n, region c) = tile tip 1 := by
  refine Set.Subset.antisymm (iUnion_subset fun _ _ hp => inside_unit hp) ?_
  intro p hp
  rcases covering hp n with h|⟨i,hi,h|h⟩
  · exact mem_iUnion.mpr ⟨none,h⟩
  · exact mem_iUnion.mpr ⟨some (⟨i,hi⟩,false),h⟩
  exact mem_iUnion.mpr ⟨some (⟨i,hi⟩,true),h⟩

theorem earlier_disjoint {c l : Cell n} (h : depth c < depth l) :
    Disjoint (interior (region c)) (interior (region l)) := by
  symm
  apply interior_separation (r:=radius c/2) (c:=1) zero_lt_one
  · intro p hp
    rw [one_mul]
    exact (inside_tip hp).2.2.trans (scale_strict h)
  intro p hp
  rw [one_mul]
  exact shell_lower (shell_before h) hp

theorem shell_disjoint (r : ℝ) :
    Disjoint (interior (tile innerRing r)) (interior (tile outer r)) :=
  interior_separation (r:=r) (by norm_num : (0:ℝ) < 2)
    (fun _ hp => hp.2.2) (fun _ hp => hp.2.1)

theorem regions_disjoint {c l : Cell n} (h : c ≠ l) :
    Disjoint (interior (region c)) (interior (region l)) := by
  rcases lt_trichotomy (depth c) (depth l) with e|e|e
  · exact earlier_disjoint e
  · rcases c with _ | ⟨i,f⟩ <;> rcases l with _ | ⟨j,g⟩
    · contradiction
    · exact False.elim (j.isLt.ne e.symm)
    · exact False.elim (i.isLt.ne e)
    have eq : i = j := Fin.ext e
    subst j
    cases f <;> cases g
    · contradiction
    · exact (shell_disjoint _).symm
    · exact shell_disjoint _
    contradiction
  exact (earlier_disjoint e).symm

#print axioms union_eq
#print axioms regions_disjoint

end NonLocalLib.Kernel.Corner

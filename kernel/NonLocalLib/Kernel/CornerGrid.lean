module

public import NonLocalLib.Kernel.CornerInterpolant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform triangulation with one corner removed

Use unit grid coordinates. The triangle at the origin, cut out by
x+y ≤ 1, will be filled by the independently graded corner mesh. The
complete triangle has side length m before rescaling.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

/-- The two halves of the square with lower-left corner (i,j). -/
structure Index (m : ℕ) where
  i : ℕ
  j : ℕ
  flipped : Bool
  fits : if flipped then i+j+2 ≤ m else 1 ≤ i+j ∧ i+j+1 ≤ m

variable {m : ℕ}

theorem Index.bound (q : Index m) : q.i + q.j + 1 ≤ m := by
  have h := q.fits
  split at h
  · omega
  exact h.2

def Index.code (q : Index m) : Fin m × Fin m × Bool :=
  (⟨q.i,by have := q.bound; omega⟩,⟨q.j,by have := q.bound; omega⟩,q.flipped)

theorem Index.code_inj : Function.Injective (Index.code (m:=m)) := by
  rintro ⟨i,j,b,h⟩ ⟨k,l,e,h'⟩ he
  simp [Index.code] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

noncomputable instance (m : ℕ) : Fintype (Index m) := Fintype.ofInjective _ Index.code_inj

/-- Chart and inverse chart are translations or central reflections. -/
def chart (q : Index m) (p : Plane) :=
  if q.flipped then pt (q.i+1) (q.j+1) - p else p - pt q.i q.j

def place (q : Index m) (p : Plane) :=
  if q.flipped then pt (q.i+1) (q.j+1) - p else p + pt q.i q.j

@[simp] theorem chart_place (q : Index m) (p : Plane) : chart q (place q p) = p := by
  simp only [chart,place]
  split <;> simp

@[simp] theorem place_chart (q : Index m) (p : Plane) : place q (chart q p) = p := by
  simp only [chart,place]
  split <;> simp

theorem chart_dist (q : Index m) (p v : Plane) :
    dist (chart q p) (chart q v) = dist p v := by
  unfold chart
  split
  · rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
  simp

theorem chart_affine (q : Index m) (p v : Plane) {a b : ℝ} (h : a+b = 1) :
    chart q (a • p + b • v) = a • chart q p + b • chart q v := by
  unfold chart
  split <;> ext k <;>
    simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    rw [show a = 1-b by linarith] <;> ring

def simplex (q : Index m) := chart q ⁻¹' tile .tip 1

theorem simplex_compact (q : Index m) : IsCompact (simplex q) := by
  have hc : Continuous (place q) := by
    unfold place
    split <;> fun_prop
  have he : simplex q = place q '' tile .tip 1 := by
    ext p
    exact ⟨fun hp => ⟨chart q p,hp,place_chart q p⟩,by
      rintro ⟨v,hv,rfl⟩
      simpa only [simplex,mem_preimage,chart_place] using hv⟩
  rw [he]
  exact (tile_compact _ zero_lt_one).image hc

theorem simplex_convex (q : Index m) : Convex ℝ (simplex q) := by
  intro p hp v hv a b ha hb h
  change chart q _ ∈ tile .tip 1
  rw [chart_affine q p v h]
  exact tile_convex _ _ hp hv ha hb h

theorem simplex_inball (q : Index m) :
    closedBall (place q (center .tip 1)) (2/64) ⊆ simplex q := by
  intro p hp
  apply tile_inball .tip zero_lt_one
  rw [mem_closedBall,mul_one]
  rw [mem_closedBall,← chart_dist q,chart_place] at hp
  exact hp

theorem simplex_diam {q : Index m} {p v : Plane} (hp : p ∈ simplex q) (hv : v ∈ simplex q) :
    dist p v ≤ 2 := by
  rw [← chart_dist q,← mul_one (2:ℝ)]
  exact tile_diameter (j:=.tip) hp hv

theorem member (q : Index m) (p : Plane) :
    p ∈ simplex q ↔
      if q.flipped then p 0 ≤ q.i+1 ∧ p 1 ≤ q.j+1 ∧ (q.i:ℝ)+q.j+1 ≤ p 0+p 1
      else (q.i:ℝ) ≤ p 0 ∧ (q.j:ℝ) ≤ p 1 ∧ p 0+p 1 ≤ (q.i:ℝ)+q.j+1 := by
  unfold simplex
  rw [mem_preimage,chart]
  split <;> simp only [tile,mem_ofPred_eq,PiLp.sub_apply,pt_x,pt_y] <;>
    constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem square {q : Index m} {p : Plane} (hp : p ∈ simplex q) :
    (q.i:ℝ) ≤ p 0 ∧ p 0 ≤ q.i+1 ∧ (q.j:ℝ) ≤ p 1 ∧ p 1 ≤ q.j+1 := by
  rw [member] at hp
  split at hp <;> obtain ⟨x,y,z⟩ := hp <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem strip {q : Index m} {p : Plane} (hp : p ∈ simplex q) :
    1 ≤ p 0+p 1 ∧ p ∈ tile .tip m := by
  obtain ⟨a,b,c,d⟩ := square hp
  have hf := q.fits
  rw [member] at hp
  have hi : 0 ≤ (q.i:ℝ) := by positivity
  have hj : 0 ≤ (q.j:ℝ) := by positivity
  split at hf
  · next he =>
      rw [ite_eq_left he] at hp
      have e : (q.i:ℝ)+q.j+2 ≤ m := by exact_mod_cast hf
      exact ⟨by linarith [hp.2.2],hi.trans a,hj.trans c,by linarith⟩
  next he =>
    rw [ite_eq_right he] at hp
    have e : (1:ℝ) ≤ (q.i:ℝ)+q.j := by exact_mod_cast hf.1
    have e' : (q.i:ℝ)+q.j+1 ≤ m := by exact_mod_cast hf.2
    exact ⟨by linarith,hi.trans a,hj.trans c,hp.2.2.trans e'⟩

#print axioms simplex_convex
#print axioms strip

end NonLocalLib.Kernel.Corner.Grid

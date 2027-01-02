module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three triangle shapes for dyadic corner refinement

The large reference triangle is cut along the line 2x+y=r and then
along x+y=r/2. This leaves two outer cells and a half-sized copy
of the original triangle. All coordinates below are Euclidean.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

@[simp] theorem pt_x (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_y (a b : ℝ) : pt a b 1 = b := rfl

theorem distance (p q : Plane) : dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

theorem coord_bound (p q : Plane) :
    |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [distance,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [distance,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem dist_add (p q : Plane) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [distance,add_sq,sq_abs,sq_abs]
  linarith only [mul_nonneg (abs_nonneg (p 0 - q 0)) (abs_nonneg (p 1 - q 1))]

inductive Shape where
  | tip
  | outer
  | innerRing

open Shape

def tile : Shape → ℝ → Set Plane
  | tip, r => {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ r}
  | outer, r => {p | 0 ≤ p 1 ∧ r ≤ 2*p 0 + p 1 ∧ p 0 + p 1 ≤ r}
  | innerRing, r => {p | 0 ≤ p 0 ∧ r/2 ≤ p 0 + p 1 ∧ 2*p 0 + p 1 ≤ r}

def center : Shape → ℝ → Plane
  | tip, r => pt (r/4) (r/4)
  | outer, r => pt (r/2) (r/4)
  | innerRing, r => pt (r/8) (5*r/8)

variable {j : Shape} {p q : Plane} {r : ℝ}

theorem tile_closed (j : Shape) (r : ℝ) : IsClosed (tile j r) := by
  cases j <;> simp only [tile,Set.ofPred_and] <;>
    refine IsClosed.inter (isClosed_le ?_ ?_) (IsClosed.inter (isClosed_le ?_ ?_)
      (isClosed_le ?_ ?_)) <;> fun_prop

theorem inside_tip (hp : p ∈ tile j r) : p ∈ tile tip r := by
  cases j
  · exact hp
  all_goals
    simp only [tile,mem_ofPred_eq] at hp ⊢
    rcases hp with ⟨h₀,h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem bounds (hp : p ∈ tile j r) : 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ r ∧ p 1 ≤ r := by
  obtain ⟨hx,hy,h⟩ := inside_tip hp
  exact ⟨hx,hy,by linarith,by linarith⟩

theorem tile_diameter (hp : p ∈ tile j r) (hq : q ∈ tile j r) : dist p q ≤ 2*r := by
  obtain ⟨a,b,c,d⟩ := bounds hp
  obtain ⟨e,f,g,h⟩ := bounds hq
  refine (dist_add p q).trans ?_
  rw [two_mul]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem tile_compact (j : Shape) (hr : 0 < r) : IsCompact (tile j r) := by
  refine (isCompact_closedBall (pt 0 0) (2*r)).of_isClosed_subset (tile_closed j r) ?_
  intro p hp
  apply mem_closedBall.mpr
  exact tile_diameter (inside_tip hp) ⟨le_rfl,le_rfl,by simp [hr.le]⟩

theorem tile_inball (j : Shape) (hr : 0 < r) :
    closedBall (center j r) (2*r / 64) ⊆ tile j r := by
  intro p hp
  have he := mem_closedBall.mp hp
  have hx := abs_le.mp ((coord_bound _ _).1.trans he)
  have hy := abs_le.mp ((coord_bound _ _).2.trans he)
  cases j <;> simp only [tile,mem_ofPred_eq,center,pt_x,pt_y] at hx hy ⊢ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem tile_convex (j : Shape) (r : ℝ) : Convex ℝ (tile j r) := by
  intro p hp q hq a b ha hb hab
  cases j <;> simp only [tile,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hp hq ⊢
  all_goals
    obtain ⟨x,y,z⟩ := hp
    obtain ⟨i,k,l⟩ := hq
    have key := congrArg (fun t : ℝ => t*r) hab
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

/-- Separation across either of the two slopes used in the construction. -/
theorem interior_separation {A B : Set Plane} {c r : ℝ} (hc : 0 < c)
    (ha : ∀ p ∈ A, c*p 0 + p 1 ≤ r) (hb : ∀ p ∈ B, r ≤ c*p 0 + p 1) :
    Disjoint (interior A) (interior B) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let q := pt (p 0 + δ/2) (p 1)
  have hd : q ∈ ball p δ := by
    apply mem_ball.mpr
    apply (dist_add q p).trans_lt
    simp only [q,pt_x,pt_y,add_sub_cancel_left,sub_self,abs_zero,add_zero,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h₁ := ha q (interior_subset (h hd))
  have h₂ := hb p (interior_subset hq)
  simp only [q,pt_x,pt_y] at h₁
  nlinarith only [h₁,h₂,mul_pos hc hδ]

theorem shell_lower (hj : j ≠ tip) (hp : p ∈ tile j r) : r/2 ≤ p 0 + p 1 := by
  cases j
  · contradiction
  · change 0 ≤ p 1 ∧ r ≤ 2*p 0+p 1 ∧ p 0+p 1 ≤ r at hp
    linarith [hp.1,hp.2.1]
  exact hp.2.1

theorem shell_cover (hp : p ∈ tile tip r) :
    p ∈ tile tip (r/2) ∨ p ∈ tile outer r ∨ p ∈ tile innerRing r := by
  rcases le_total (p 0+p 1) (r/2) with h|h
  · exact Or.inl ⟨hp.1,hp.2.1,h⟩
  rcases le_total r (2*p 0+p 1) with e|e
  · exact Or.inr (Or.inl ⟨hp.2.1,e,hp.2.2⟩)
  exact Or.inr (Or.inr ⟨hp.1,h,e⟩)

#print axioms tile_convex
#print axioms tile_inball

end NonLocalLib.Kernel.Corner

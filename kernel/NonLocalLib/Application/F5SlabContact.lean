module

public import NonLocalLib.Application.F5SlabThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, density of points admitting an interior tangent ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem crosses (hc : IsPreconnected K) (hu : x ∈ K) (hv : y ∈ K)
    (hx : x ∈ E) (hy : y ∉ E) : ∃ z ∈ K, z ∈ frontier E := by
  by_contra! hno
  have h₁ (y : X) (hy : y ∈ K) (he : y ∈ E) : y ∈ interior E :=
    Classical.byContradiction fun hh => hno y hy ⟨subset_closure he,hh⟩
  have h₂ (y : X) (hy : y ∈ K) (he : y ∉ E) : y ∈ interior Eᶜ :=
    Classical.byContradiction fun hh => hno y hy (by
      rw [← frontier_compl]
      exact ⟨subset_closure he,hh⟩)
  have h : K ⊆ interior E ∪ interior Eᶜ := fun z hz =>
    (em (z ∈ E)).elim (fun he => Or.inl (h₁ _ hz he)) (fun he => Or.inr (h₂ _ hz he))
  obtain ⟨w,_,h₃,h₄⟩ := hc (interior E) (interior Eᶜ) isOpen_interior isOpen_interior
    h ⟨x,hu,h₁ x hu hx⟩ ⟨y,hv,h₂ y hv hy⟩
  exact (show w ∉ E from interior_subset h₄) (interior_subset h₃)

theorem tangent_exists [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hrep : Representative Ω E) (hx : Boundary x E) (hr : 0 < r)
    (ho : closedBall x (8*r) ⊆ Ω) :
    ∃ z ∈ ball x (2*r), z ∈ frontier E ∧ ∃ y, 0 < dist y z ∧ ball y (dist y z) ⊆ E := by
  obtain ⟨L,hL,hb⟩ := slope_bound
  obtain ⟨η,hη,hη'⟩ := tiny_fraction (areaMin_pos n hL)
    (mul_pos (areaMax_pos n hL) (by positivity : (0:ℝ) < 4^n))
  rw [← mul_assoc] at hη'
  obtain ⟨y,hy,hd⟩ := (m.reverse he).cork he.compl hL hb hr ho
    (complement_boundary hx) hrep.compl hη hη'
  rw [flip] at hd
  have hp := mul_pos hη.1 hr
  have hye : y ∈ E := Classical.byContradiction fun h => by linarith [outside_sign h]
  rw [signedDistance,ite_eq_left hye,neg_neg] at hd
  obtain ⟨z,hz,hz'⟩ := isClosed_frontier.exists_infDist_eq_dist ⟨x,boundary_frontier hx⟩ y
  have hp' : 0 < dist y z := by linarith
  have hlow (w : X) (hw : w ∈ frontier E) : dist y z ≤ dist y w :=
    hz' ▸ infDist_le_dist_of_mem hw
  refine ⟨z,mem_ball.mpr ?_,hz,y,hp',?_⟩
  · linarith [dist_triangle z y x,dist_comm z y,mem_ball.mp hy,hlow x (boundary_frontier hx)]
  intro u hu
  by_contra h
  obtain ⟨w,hw,hwe⟩ := crosses (convex_ball y (dist y z)).isPreconnected
    (mem_ball_self hp') hu hye h
  linarith [mem_ball.mp hw,dist_comm y w,hlow w hwe]

#print axioms tangent_exists

end NonLocalLib.Application.F5.ClassicalArea

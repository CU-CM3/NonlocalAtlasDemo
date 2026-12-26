module

public import NonLocalLib.Application.F5StationaryArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a ball of the complementary phase on every scale

Boundary points use the two-phase convention in Section 4. This
prohibits geometric boundary points created by changing a set on
a dense null subset.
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

open NonLocalLib.Application.F5Density (Boundary)

def Representative (Ω E : Set X) := ∀ z ∈ Ω, z ∈ frontier E → Boundary z E

theorem Representative.compl (h : Representative Ω E) : Representative Ω Eᶜ := by
  intro z hz hz'
  rw [frontier_compl] at hz'
  exact complement_boundary (h _ hz hz')

theorem Approx.cork [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hx : closedBall x (8*r) ⊆ Ω) (hxe : Boundary x E) (hrep : Representative Ω E)
    (hη : η ∈ Ioc (0:ℝ) 1)
    (hs : η * areaMax n L * 4^n < areaMin n L) :
    ∃ y ∈ ball x r, η*r/2 ≤ signedDistance E y := by
  let g := shield x (2*r) (2*r)
  have hp := mul_pos hη.1 hr
  have hg : WeightFn g := shield_weight x (2*r) (2*r)
  have hη' := mul_le_of_le_one_left hr.le hη.2
  have hq : closedBall x (r+η*r) ⊆ closedBall x (r+r) := closedBall_subset_closedBall (by linarith)
  have hs' := (closedBall_subset_closedBall (show r+r ≤ 8*r by linarith)).trans hx
  by_contra! hh
  have hlow : portion n L * volume.real (Eᶜ ∩ ball x r) ≤ η*r*m.area g := by
    rw [← m.area_reverse he hg]
    refine (m.reverse he).local_lower he.compl (portion_pos n hL) hp hg
      (shield_nn _ _ _) ?_ (hq.trans hs') ?_
    · intro z hz
      exact (shield_inner (by positivity : 0 < 2*r) (by positivity : 0 < 2*r)
        (closedBall_subset_closedBall (by linarith) hz)).ge
    intro y hy
    have hd := hh y hy.2
    rw [signedDistance,ite_eq_right hy.1] at hd
    obtain ⟨z,hz,hz'⟩ := (infDist_lt_iff ⟨x,boundary_frontier hxe⟩).mp hd
    have ho : closedBall z (η*r/2) ⊆ Ω := by
      intro w hw
      apply hx
      rw [mem_closedBall]
      linarith [mem_closedBall.mp hw,dist_triangle w z x,dist_triangle z y x,
        dist_comm z y,mem_ball.mp hy.2]
    rw [compl_compl]
    exact m.part he hL hb hp ho (hrep _ (ho (mem_closedBall_self (by positivity))) hz) hz'.le

  have hu : (4*r) * m.area g ≤ areaMax n L * (4*r)^n := by
    refine m.upper he hL hb (by positivity) (x := x) ?_ hg (shield_le _ _ _) ?_
    · rwa [show 2*(4*r) = 8*r by ring]
    intro z hz
    exact shield_outer (by positivity) (by positivity) (by rwa [show 2*r+2*r=4*r by ring])
  have hl := (m.reverse he).phase_volume he.compl hL hb (by positivity : 0 < r/8)
    ((closedBall_subset_closedBall (by linarith)).trans hx) (complement_boundary hxe)
  have hv : diskMass Eᶜ x (r/8) ≤ volume.real (Eᶜ ∩ ball x r) :=
    measureReal_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
      (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)
  have ht := (mul_le_mul_of_nonneg_left (hl.trans hv) (portion_pos n hL).le).trans hlow
  rw [show r/8 = (1/8:ℝ)*r by ring,mul_pow] at ht
  rw [mul_pow] at hu
  have hu' : r * m.area g ≤ areaMax n L * (4^n * r^n) :=
    le_trans (by linarith [mul_nonneg hr.le (m.area_pos hg (shield_nn _ _ _))]) hu
  unfold areaMin at hs
  linarith [mul_lt_mul_of_pos_right hs (pow_pos hr n),mul_le_mul_of_nonneg_left hu' hη.1.le]

#print axioms Approx.cork

end NonLocalLib.Application.F5.ClassicalArea

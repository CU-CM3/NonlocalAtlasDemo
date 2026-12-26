module

public import NonLocalLib.Application.F5StationaryDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, lower and upper mass estimates for smooth weights at a boundary point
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

def portion (n : ℕ) (L : ℝ) := lowerVolume n L * (1/2:ℝ)^n / unitVolume n

def areaMin (n : ℕ) (L : ℝ) := portion n L * lowerVolume n L * (1/8:ℝ)^n

def areaMax (n : ℕ) (L : ℝ) := 2*L*2^n * unitVolume n

theorem portion_pos (n : ℕ) (hL : 0 < L) : 0 < portion n L :=
  div_pos (mul_pos (lowerVolume_pos _ hL) (by positivity)) (unitVolume_pos n)

theorem areaMin_pos (n : ℕ) (hL : 0 < L) : 0 < areaMin n L :=
  mul_pos (mul_pos (portion_pos _ hL) (lowerVolume_pos _ hL)) (by positivity)

theorem areaMax_pos (n : ℕ) (hL : 0 < L) : 0 < areaMax n L :=
  mul_pos (by positivity) (unitVolume_pos n)

theorem Approx.part [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hy : closedBall y (r/2) ⊆ Ω) (hye : Boundary y E)
    (hd : dist x y ≤ r/2) :
    portion n L * (r^n*unitVolume n) ≤ diskMass E x r := by
  have hp := unitVolume_pos n
  have heq : portion n L * (r^n*unitVolume n) = lowerVolume n L * (r/2)^n := by
    rw [portion,show r/2 = (1/2:ℝ)*r by ring,mul_pow]
    field_simp
  rw [heq]
  exact (m.phase_volume he hL hb (half_pos hr) hy hye).trans (disk_near E (by linarith))

theorem Approx.area_lower [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hx : closedBall x r ⊆ Ω) (hxe : Boundary x E)
    (hg : WeightFn g) (hg' : ∀ z, 0 ≤ g z) (h1 : ∀ z ∈ closedBall x r, 1 ≤ g z) :
    areaMin n L * r^n ≤ r * m.area g := by
  have hp := portion_pos n hL
  have hu : closedBall x (r/4+r/2) ⊆ closedBall x r :=
    closedBall_subset_closedBall (by linarith)
  have hm := m.local_lower he hp (half_pos hr) hg hg' (x := x) (r := r/4)
    (fun _ hz => h1 _ (hu hz)) (hu.trans hx) (by
      intro z hz
      exact (m.reverse he).part he.compl hL hb (half_pos hr)
        ((closedBall_subset_closedBall (by linarith)).trans hx)
        (complement_boundary hxe) (by linarith [mem_ball.mp hz.2]))
  have hl := m.phase_volume he hL hb (by positivity : 0 < r/8)
    ((closedBall_subset_closedBall (by linarith)).trans hx) hxe
  have hs : diskMass E x (r/8) ≤ volume.real (E ∩ ball x (r/4)) :=
    measureReal_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
      (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)
  have hk := (mul_le_mul_of_nonneg_left (hl.trans hs) hp.le).trans hm
  rw [show r/8 = (1/8:ℝ)*r by ring,mul_pow] at hk
  unfold areaMin
  linarith [mul_nonneg hr.le (m.area_pos hg hg')]

theorem Approx.upper (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hx : closedBall x (2*r) ⊆ Ω) (hg : WeightFn g) (h1 : ∀ z, g z ≤ 1)
    (hs : ∀ z ∉ closedBall x r, g z = 0) :
    r * m.area g ≤ areaMax n L * r^n := by
  have hu := m.area_upper he hL hb hr hr (by rw [← two_mul]; exact hx) hg h1 hs
  have hm : diskMass E x (r+r) ≤ volume.real (closedBall x (r+r)) :=
    measureReal_mono inter_subset_right (isCompact_closedBall _ _).measure_lt_top.ne
  rw [disk_volume x (by positivity),← two_mul,mul_pow] at hm
  rw [← two_mul] at hu
  unfold areaMax
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*L by positivity)]

#print axioms Approx.area_lower
#print axioms Approx.upper

end NonLocalLib.Application.F5.ClassicalArea

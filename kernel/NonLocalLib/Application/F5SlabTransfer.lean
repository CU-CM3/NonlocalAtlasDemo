module

public import NonLocalLib.Application.F5SlabComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, passing one pointwise height estimate to a neighbor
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

theorem plane_sum (e : X) (ε : ℝ) :
    planeHeight e ε + planeHeight (-e) ε = (fun _ => 2*ε) := by
  ext z
  rw [Pi.add_apply,planeHeight,planeHeight,inner_neg_left]
  ring

theorem plane_neg (e : X) (x : X) (ε : ℝ) :
    planeHeight (-e) ε x = 2*ε - planeHeight e ε x := by
  rw [planeHeight,planeHeight,inner_neg_left]; ring

theorem Approx.upper_mean [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E) (hu : ‖e‖ = 1)
    (hr : 0 < r) (ho : closedBall x r ⊆ Ω) (hx : x ∈ frontier E)
    (hε : 0 ≤ ε) (hp : ∀ y ∈ closedBall x r, y ∈ frontier E → |⟪e,y⟫| ≤ ε)
    (hratio : m.ratioArea x r ≤ flatCost e + η) :
    m.mean (planeHeight e ε) x r ≤ planeHeight e ε x * flatCost e + 2*ε*η := by
  have hv : ‖-e‖ = 1 := by simpa using hu
  have hh := m.mean_value he hrep hv hr ho hx (a:=ε) (by
    intro y hy hz
    rw [planeHeight,inner_neg_left]
    linarith [(abs_le.mp (hp y hy hz)).2])
  rw [flatCost_eq hv hu,plane_neg] at hh
  have hs := m.mean_add (plane_smooth₁ e ε) (plane_smooth₁ (-e) ε) x hr
  rw [plane_sum,m.mean_const _ _ hr] at hs
  linarith [mul_le_mul_of_nonneg_left hratio hε]

theorem Approx.transfer [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E) (hu : ‖e‖ = 1)
    (hr : 0 < r) (hs : 0 < s) (hd : dist y x + s ≤ 2*r/3)
    (ho : closedBall x r ⊆ Ω) (hx : x ∈ frontier E) (hy : y ∈ frontier E)
    (hε : 0 ≤ ε) (hp : ∀ z ∈ closedBall x r, z ∈ frontier E → |⟪e,z⟫| ≤ ε)
    (hratio : m.ratioArea x r ≤ flatCost e + η) :
    planeHeight e ε y * flatCost e ≤ (2*r^n/s^n) * (planeHeight e ε x * flatCost e + 2*ε*η) := by
  have hsub : closedBall y s ⊆ closedBall x r := fun z hz =>
    mem_closedBall.mpr (by linarith [dist_triangle z y x,mem_closedBall.mp hz])
  have hn (z : X) (hz : z ∈ closedBall x r) (hf : z ∈ frontier E) :
      0 ≤ planeHeight e ε z := by rw [planeHeight]; linarith [(abs_le.mp (hp z hz hf)).1]
  exact (m.mean_value he hrep hu hs (hsub.trans ho) hy
    (fun z hz => hn z (hsub hz))).trans ((m.compare_means he
      (plane_smooth₁ e ε) hr hs hd hn).trans (mul_le_mul_of_nonneg_left
        (m.upper_mean he hrep hu hr ho hx hε hp hratio) (by positivity)))

#print axioms Approx.transfer

end NonLocalLib.Application.F5.ClassicalArea

module

public import NonLocalLib.Application.F5StationarySmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, small volume forces geometric decay of the phase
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

def shield (x : X) (r d : ℝ) := (fun _ => (1:ℝ)) - outsideRamp x r d

theorem shield_weight (x : X) (r d : ℝ) : WeightFn (shield x r d) :=
  (weight_const n 1).sub (ramp_weight x r d)

theorem shield_nn (x : X) (r d : ℝ) (y : X) : 0 ≤ shield x r d y :=
  sub_nonneg.mpr (ramp_range x y r d).2

theorem shield_le (x : X) (r d : ℝ) (y : X) : shield x r d y ≤ 1 :=
  sub_le_self _ (ramp_range x y r d).1

theorem shield_inner (hr : 0 < r) (hd : 0 < d) (hy : y ∈ closedBall x r) :
    shield x r d y = 1 := by
  rw [shield,Pi.sub_apply,ramp_inner hr hd hy,sub_zero]

theorem shield_outer (hr : 0 < r) (hd : 0 < d) (hy : y ∉ closedBall x (r+d)) :
    shield x r d y = 0 := by
  rw [shield,Pi.sub_apply,ramp_outer hr hd hy,sub_self]

theorem disk_complement (he : MeasurableSet E) (x : X) (hr : 0 < r) :
    diskMass Eᶜ x r = r^n * unitVolume n - diskMass E x r := by
  rw [diskMass,show Eᶜ ∩ closedBall x r = closedBall x r \ (E ∩ closedBall x r) by
    ext; simp; tauto,measureReal_sdiff inter_subset_right
      (he.inter measurableSet_closedBall) (isCompact_closedBall _ _).measure_lt_top.ne,
      disk_volume x hr.le]
  rfl

theorem disk_near (E : Set X) (hd : dist x y + r ≤ R) :
    diskMass E y r ≤ diskMass E x R := by
  apply measureReal_mono _ (disk_finite _ _ _)
  refine inter_subset_inter_right _ (fun z hz => mem_closedBall.mpr ?_)
  linarith [mem_closedBall.mp hz,dist_triangle z y x,dist_comm y x]

theorem Approx.decay (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r) (hd : 0 < d)
    (hx : closedBall x (r+4*d) ⊆ Ω) (hη : η ∈ Ioc (0:ℝ) 1)
    (hsmall : diskMass E x (r+4*d) ≤ (η*d)^n * unitVolume n /2) :
    diskMass E x r ≤ 4*L*η * diskMass E x (r+4*d) := by
  let g := shield x (r+2*d) d
  have hg : WeightFn g := shield_weight _ _ _
  have hp : 0 < η*d := mul_pos hη.1 hd
  have hle := mul_le_of_le_one_left hd.le hη.2
  have hlow : (1/2:ℝ) * volume.real (E ∩ ball x (r+d)) ≤ η*d*m.area g := by
    refine m.local_lower he (by norm_num) hp hg (shield_nn _ _ _) ?_ ?_ ?_
    · intro z hz
      exact (shield_inner (by positivity : 0 < r+2*d) hd
        (closedBall_subset_closedBall (by linarith) hz)).ge
    · exact (closedBall_subset_closedBall (by linarith)).trans hx
    intro z hz
    have hh : diskMass E z (η*d) ≤ diskMass E x (r+4*d) := by
      exact disk_near E (by linarith [mem_ball.mp hz.2,dist_comm z x])
    rw [disk_complement he _ hp]
    linarith
  have hu : m.area g*d ≤ 2*L*diskMass E x (r+4*d) := by
    have hs := m.area_upper he hL hb (r := r+2*d+d) (x := x) (by positivity) hd
      ((closedBall_subset_closedBall (by linarith)).trans hx) hg (shield_le _ _ _)
      (fun _ hz => shield_outer (by positivity) hd hz)
    rwa [show r+2*d+d+d = r+4*d by ring] at hs
  have hv : diskMass E x r ≤ volume.real (E ∩ ball x (r+d)) :=
    measureReal_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
      (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)
  linarith [mul_le_mul_of_nonneg_left hu hη.1.le]

#print axioms Approx.decay

end NonLocalLib.Application.F5.ClassicalArea

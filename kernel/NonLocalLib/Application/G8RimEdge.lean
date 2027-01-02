module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimWindows
public import NonLocalLib.Application.G8RimLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Location of the extreme point relative to both labels and to the inward disk
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def rim := closedBall axis (1/32)

variable {x y : Plane} {h : ℝ}

theorem row (hx : x ∈ rim) : closest x ∈ Icc (1/32:ℝ) ((15/8)/4) := by
  have hr : dist axis right = 1/16 := by
    rw [right,← show (1:ℝ)-1/16=15/16 by norm_num,center_gap,abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
  have hl : dist axis left = 31/16 := by
    have he := center_gap (31/16)
    norm_num [left,show (1:ℝ)-31/16= -15/16 by norm_num] at he ⊢
    exact he
  have hc : dist x axis ≤ 1/32 := mem_closedBall.mp hx
  unfold closest
  constructor
  · apply le_min
    · linarith [dist_triangle axis x right,dist_comm x axis]
    linarith [dist_triangle axis x left,dist_comm x axis]
  exact (min_le_left _ _).trans (by linarith [dist_triangle x axis right])

theorem margin (ht : h ≤ 1/128) (hx : dist x axis ≤ h/8) :
    x ∈ rim ∧ 2*h < closest x ∧ 1/64 ≤ closest x-2*h := by
  have hr : x ∈ rim := mem_closedBall.mpr (by linarith)
  have he := (row hr).1
  exact ⟨hr,by linarith,by linarith⟩

theorem positive_step (hh : 0 < h) (hx : dist x axis ≤ h/8) (hy : y ∈ inward h) :
    dist y x ≤ h ∧ h/4 ≤ x 0-y 0 := by
  have h1 : dist y (along (1-h/2)) < h/8 := mem_ball.mp hy
  have hc := center_gap (h/2)
  rw [abs_of_pos (by positivity : 0 < h/2),dist_comm] at hc
  have hx' := coord_gap x 1
  rw [show along 1 = axis from one_smul _ _] at hx'
  constructor
  · linarith [dist_triangle y (along (1-h/2)) axis,dist_triangle y axis x,dist_comm axis x]
  exact by linarith [(abs_le.mp hx').1,(abs_le.mp (coord_gap y (1-h/2))).2]

end NonLocalLib.Application.G8.Rim

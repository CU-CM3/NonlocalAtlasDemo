module

public import NonLocalLib.Application.F4CoverCubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, volume estimates for cubes and stretched cubes
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

theorem closed_mass (z : X) (hr : 0 ≤ r) :
    volume.real (closedBall z r) = r ^ n * V n := by
  rw [measureReal_def, Measure.addHaar_closedBall _ _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [Space,finrank_euclideanSpace_fin,V,measureReal_def]

theorem stretch_bound (Q : Cube n) :
    Q.stretch ⊆ closedBall Q.center (Real.sqrt n*(8*Real.sqrt n*Q.half)) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact norm_coord (fun i => (hz i).le) (by have := Q.positive; positivity)

theorem stretch_finite (Q : Cube n) : vol Q.stretch ≠ ⊤ :=
  measure_ne_top_of_subset Q.stretch_bound (isCompact_closedBall _ _).measure_lt_top.ne

theorem body_finite (Q : Cube n) : vol Q.body ≠ ⊤ :=
  measure_ne_top_of_subset Q.subset_lid Q.compact_lid.measure_lt_top.ne

theorem body_lower (Q : Cube n) : Q.half^n * V n ≤ volume.real Q.body := by
  rw [← ball_mass Q.center Q.positive]
  exact measureReal_mono Q.inner_ball Q.body_finite

theorem body_upper (hr : 0 < r) (hw : Q.width = r/4) :
    volume.real Q.body ≤ r^n * V n := by
  rw [← ball_mass Q.center hr]
  exact measureReal_mono (Q.subset_lid.trans (Q.outer_ball.trans
    (closedBall_subset_ball (by linarith)))) measure_ball_ne_top

theorem stretch_cap (hr : 0 < r) (hQ : Q.width = r/4)
    (hx : x ∈ Q.lid) (hw : ‖w‖ = 3*r/4) (hz : z ∈ ball w (r/64)) :
    x+z ∈ Q.stretch := by
  have hn : ‖z‖ < 7*r/8 := by
    linarith [dist_triangle z w 0,dist_zero_right w,dist_zero_right z,mem_ball.mp hz]
  have hd := dist_triangle (x+z) x Q.center
  rw [dist_eq_norm (x+z) x,add_sub_cancel_left] at hd
  have hx' := mem_closedBall.mp (Q.outer_ball hx)
  unfold width at hQ hx'
  intro i
  exact (coord_distance _ _ i).trans_lt (by linarith)

end Cube

end NonLocalLib.Application.F4.ABP

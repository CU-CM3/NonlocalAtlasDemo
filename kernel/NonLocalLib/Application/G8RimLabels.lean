module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimDisk
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A smooth weight away from the two labels with exponent two
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace Classical ContDiff

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def cut (z : Plane) : ContDiffBump z := ⟨1/2,3/4,by norm_num,by norm_num⟩

def singular (z x : Plane) : ℝ := cut z x / ‖x-z‖^2

def γ (x : Plane) := 1 + singular right x + singular left x

def closest (x : Plane) := min (dist x right) (dist x left)

def η (r : ℝ) : ℝ := if r ≤ 1 then 1 else 0

theorem cutoff : Radial η 1 := by
  refine ⟨one_pos,Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun r _ => ?_,fun t ht => ?_⟩
  · unfold η; split <;> exact ⟨by norm_num,by norm_num⟩
  exact ite_eq_right (by linarith : ¬t ≤ 1)

theorem lower (x : Plane) : 1 ≤ γ x := by
  have hp (z : Plane) : 0 ≤ singular z x :=
    div_nonneg (cut z).nonneg (sq_nonneg _)
  unfold γ
  linarith [hp left,hp right]

theorem formula {x : Plane} (hx : closest x ≤ (15/8)/4) :
    γ x = 1 + (1/closest x)^2 := by
  have he (z : Plane) (hz : dist x z ≤ (15/8)/4) :
      singular z x = (1/dist x z)^2 := by
    rw [singular,(cut z).one_of_mem_closedBall (mem_closedBall.mpr
      (show dist x z ≤ 1/2 by linarith)),dist_eq_norm,div_pow,one_pow]
  have hf (z : Plane) (hz : 3/4 ≤ dist x z) : singular z x = 0 := by
    rw [singular,(cut z).zero_of_le_dist hz,zero_div]
  have hd := dist_triangle right x left
  rw [labels.2.2,dist_comm right] at hd
  unfold γ
  unfold closest at hx ⊢
  rcases le_total (dist x right) (dist x left) with hp|hp
  · rw [min_eq_left hp] at hx ⊢
    rw [he right hx,hf left (by linarith),add_zero]
  rw [min_eq_right hp] at hx ⊢
  rw [he left hx,hf right (by linarith),add_zero]

theorem smooth {x : Plane} (hx : 0 < closest x) : ContDiffAt ℝ ∞ γ x := by
  have hc (z : Plane) (hz : 0 < dist x z) : ContDiffAt ℝ ∞ (singular z) x := by
    rw [dist_eq_norm] at hz
    have hb : ContDiff ℝ ∞ (cut z : Plane → ℝ) := (cut z).contDiff
    have hd : ContDiff ℝ ∞ (fun y : Plane => ‖y-z‖^2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact hb.contDiffAt.div hd.contDiffAt (pow_ne_zero _ hz.ne')
  exact (contDiffAt_const.add (hc right (lt_min_iff.mp hx).1)).add
    (hc left (lt_min_iff.mp hx).2)

end NonLocalLib.Application.G8.Rim

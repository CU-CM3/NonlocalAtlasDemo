module

public import NonLocalLib.Application.E6CylinderEvolution
public import NonLocalLib.Application.E6VariationRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frozen-grid comparison for a general cylinder flow
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6StepMoment E6EulerGrid E6EulerConvergence E6EulerContinuity
open NonLocalLib.Kernel ContractiveExtension
open E6Continue.Spectral.Variation (err err_limit err_small)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : Resolver ν}
    {T : Flow (bounded ν)} {r a : ℝ} {τ : ℝ≥0}

theorem grid_square (hJ : Compare J) (hT : Limit J T.run) (hr : 0 < r)
    (ha : 0 < a) (u : bounded ν) (i : ℕ) (t : ℝ≥0) :
    dist (T.run t (J r u)).val ((J a)^[i] (J r u)).val ^ 2 ≤
      (((t:ℝ) - i*a)^2 + (i*a)*a) * (dist (J r u).val u.val / r)^2 := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    have h₀ := hJ.square ha ha hr u 0 i
    rw [T.start]
    simpa only [Function.iterate_zero_apply,E6EulerGrid.variance,Nat.cast_zero,zero_mul,
      add_zero,NNReal.coe_zero] using h₀
  have hl := ((hT.endpt t ht (J r u)).dist
    (tendsto_const_nhds (x := ((J a)^[i] (J r u)).val))).pow 2
  have hu : Tendsto (fun n => E6EulerGrid.variance (width t n) a t (i*a) *
      (dist (J r u).val u.val / r)^2) atTop
      (𝓝 ((((t:ℝ)-i*a)^2 + (i*a)*a) * (dist (J r u).val u.val / r)^2)) := by
    simpa only [mul_zero,add_zero,E6EulerGrid.variance] using
      ((((E6EulerGrid.width_zero t).const_mul (t:ℝ)).const_add (((t:ℝ)-i*a)^2)).add_const
        ((i*a)*a)).mul_const ((dist (J r u).val u.val / r)^2)
  apply le_of_tendsto_of_tendsto hl hu
  refine Eventually.of_forall fun n => ?_
  have h₀ := hJ.square (E6EulerGrid.width_pos ht n) ha hr u (n+1) i
  rwa [E6EulerGrid.exact_time] at h₀

theorem grid_bound (hJ : Compare J) (hT : Limit J T.run) (hr : 0 < r)
    (ha : 0 < a) (u : bounded ν) {i : ℕ} (he : i*a = (τ:ℝ)) (t : ℝ≥0) :
    dist (T.run t u).val ((J a)^[i] u).val ≤ err t τ a r (dist (J r u).val u.val) := by
  have h₀ := grid_square hJ hT hr ha u i t
  rw [he] at h₀
  have hb := Real.le_sqrt_of_sq_le h₀
  apply (dist_triangle _ ((J a)^[i] (J r u)).val _).trans
  apply add_le_add _ (hJ.close ha (J r u) u i)
  apply (dist_triangle _ (T.run t (J r u)).val _).trans
  have hc := (T.restricted t).dist_le_mul u (J r u)
  rw [NNReal.coe_one,one_mul,Subtype.dist_eq,dist_comm u.val] at hc
  exact add_le_add hc hb

end NonLocalLib.Application.E6Cylinder.Trajectories

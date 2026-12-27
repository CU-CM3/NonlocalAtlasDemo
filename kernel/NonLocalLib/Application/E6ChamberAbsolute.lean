module

public import NonLocalLib.Application.E6ChamberTrajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute continuity of all distances on a positive strip
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {a b r t : ℝ} {U : ℝ → Lp ℝ 1 ν}

theorem distances_ac (hv : HasVelocity ν a U) (hab : a ≤ b) (v : Lp ℝ 1 ν) :
    AbsolutelyContinuousOnInterval (fun t => dist (U t) v) a b := by
  obtain ⟨Q,hQ,hq,_⟩ := hv
  let μ := volume.restrict (Ioi a)
  let C := eLpNormEssSup Q μ
  have hf : C < ∞ := by
    have hh := hQ.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hQ.aestronglyMeasurable] at hh
    exact hh
  have hc : ∀ᵐ t ∂μ, ‖Q t‖ ≤ C.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := Q) (μ := μ)] with t ht
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hf.ne ht
  have hi (s : ℝ) (hs : a ≤ s) : IntervalIntegrable Q volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (ray_integrable hQ s)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal)
  apply LipschitzOnWith.of_dist_le_mul
  rw [uIcc_of_le hab]
  intro x hx y hy
  refine (dist_dist_dist_le_left _ _ _).trans ?_
  have he := intervalIntegral.integral_add_adjacent_intervals (hi y hy.1)
    ((hi y hy.1).symm.trans (hi x hx.1))
  rw [dist_eq_norm,hq _ hx.1,hq _ hy.1,add_sub_add_left_eq_sub,← he,
    add_sub_cancel_left,Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hc] with z hz h
  exact hz (lt_of_le_of_lt (le_min hy.1 hx.1) h.1)

end NonLocalLib.Application.E6Cylinder.Trajectories

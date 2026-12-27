module

public import NonLocalLib.Application.E6ChamberAbsolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided slope estimate for a distance to a stationary state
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

theorem mixed_difference (x v w : Lp ℝ 1 ν) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    dist x (mixed u v w) ≤ (1-u)*dist x v + u*dist x w := by
  simp only [mixed,dist_eq_norm]
  rw [show x - ((1-u) • v + u • w) = (1-u) • (x-v) + u • (x-w) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2),Real.norm_of_nonneg hu.1]

theorem positive_slope {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ → Y} {v : Y} (h : HasDerivAt F v t) :
    Tendsto (fun e : ℝ => e⁻¹ • (F (t-e) - F t)) (𝓝[>] 0) (𝓝 (-v)) := by
  have ht : HasDerivAt (fun e : ℝ => t-e) (-1) 0 := (hasDerivAt_id' _).const_sub _
  have h' : HasDerivAt F v (t-0) := by simpa
  have hh := h'.scomp (𝕜 := ℝ) 0 ht
  simp only [neg_smul,one_smul] at hh
  have hx := (hasDerivAt_iff_tendsto_slope_zero.mp hh).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  simpa only [Function.comp_apply,zero_add,sub_zero] using hx

theorem tangent_error {v : Lp ℝ 1 ν} (h : HasDerivAt U v t) :
    Tendsto (fun e : ℝ => dist (U t - e • v) (U (t-e)) / e) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((positive_slope h).add_const v).norm
  rw [neg_add_cancel,norm_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  have hx : e⁻¹ • (U (t-e) - U t) + v = e⁻¹ • (U (t-e) - (U t - e • v)) := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm,smul_add,inv_smul_smul₀ he'.ne']
  rw [hx,norm_smul,Real.norm_of_nonneg (inv_pos.mpr he').le,dist_comm,dist_eq_norm,
    div_eq_inv_mul]

end NonLocalLib.Application.E6Cylinder.Trajectories

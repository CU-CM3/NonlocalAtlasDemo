module

public import NonLocalLib.Application.E6ChamberDifferenceQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance inequality against one implicit step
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

theorem distance_rate {v w d : Lp ℝ 1 ν} (hr : 0 < r)
    (hU : HasDerivAt U d t)
    (hD : DifferentiableAt ℝ (fun t => dist (U t) v) t)
    (he : ∀ ε > (0:ℝ), dist (U t) v ≤ dist (U t - ε • d) (mixed (ε/r) v w)) :
    deriv (fun x => dist (U x) v) t ≤ (dist (U t) w - dist (U t) v)/r := by
  have ht : Tendsto (fun e : ℝ => U (t-e)) (𝓝[>] 0) (𝓝 (U t)) := by
    have he : Tendsto (fun e : ℝ => t-e) (𝓝[>] 0) (𝓝 (t-0)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at he
    exact hU.continuousAt.tendsto.comp he
  have h₁ := (ht.dist (tendsto_const_nhds (x := w))).sub (ht.dist
    (tendsto_const_nhds (x := v)))
  have h₂ := (positive_slope hD.hasDerivAt).add
    ((tangent_error hU).add (h₁.div_const r))
  rw [zero_add] at h₂
  rw [← sub_nonneg,sub_eq_neg_add]
  apply ge_of_tendsto h₂
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hr)] with e he₀ he₁
  have he' : 0 < e := he₀
  have hq : e/r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg he'.le hr.le,(div_le_one hr).mpr (le_of_lt he₁)⟩
  have hb := ((he e he').trans (dist_triangle _ (U (t-e)) _)).trans
    (add_le_add le_rfl (mixed_difference _ v w hq))
  rw [smul_eq_mul]
  field_simp
  field_simp at hb
  linarith only [hb]

end NonLocalLib.Application.E6Cylinder.Trajectories

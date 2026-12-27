module

public import NonLocalLib.Application.F5PlaneAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the outer cutoff in the limiting equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

theorem far_zero (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (hg : Planar.Grows α f) (x : H) :
    Tendsto (fun R => Planar.tail s R f x) atTop (𝓝 0) := by
  let F := fun R z => Planar.second f x z * Planar.weight s R z
  have hl : Tendsto (fun R => ∫ z, F R z) atTop (𝓝 (∫ _ : H, (0:ℝ))) := by
    have hi := Planar.int_second hs hs' ha ha' hf hg one_pos x
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖F 1 z‖)
      ?_ ?_ hi.norm ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact (Planar.int_second hs hs' ha ha' hf hg hr x).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      filter_upwards with z
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Planar.weight_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (Planar.weight_mono s hr z) (abs_nonneg _)
    filter_upwards with z
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop ‖z‖] with r hr
    simp [F,Planar.weight,hr.not_ge]
  simpa only [F,Planar.tail,integral_zero] using hl

end NonLocalLib.Application.F5.Passage

module
public import NonLocalLib.Kernel.AreaCalibration
public import NonLocalLib.Kernel.SliceRadialMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal moments with a bounded radial weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

def moment (W : ℝ → ℝ) (n x : Body d) := W ‖x‖ * observable n x

theorem moment_integrable (hj : Measurable W) (hW : ∀ t ∈ Ico (0:ℝ) 1, |W t| ≤ K)
    (n : Body d) : Integrable (moment W n) volume := by
  apply ((observable_integrable n).norm.const_mul K).mono'
    ((hj.comp measurable_id.norm).aestronglyMeasurable.mul (observable_integrable n).1)
  filter_upwards with x
  change ‖W ‖x‖ * observable n x‖ ≤ K * ‖observable n x‖
  rw [norm_mul,Real.norm_eq_abs (W ‖x‖)]
  by_cases hx : x ∈ ball 0 1
  · rw [mem_ball,dist_zero_right] at hx
    exact mul_le_mul_of_nonneg_right (hW _ ⟨norm_nonneg _,hx⟩) (norm_nonneg _)
  simp [observable,hx]

theorem moment_ray (h : d = k+1) (W : ℝ → ℝ) (n : Body d) (z : sphere (0 : Body d) 1) :
    (∫ r in Ioi (0:ℝ), r^k * moment W n (r • z.val)) = radialMass d W * |⟪n,z.val⟫| := by
  rw [radialMass,← integral_mul_const,← Ioi_inter_Iio,← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [moment,observable_ray n z r hr,norm_smul,mem_sphere_zero_iff_norm.mp z.property,
    mul_one,Real.norm_of_nonneg (mem_Ioi.mp hr).le]
  by_cases hh : r < 1
  · rw [ite_eq_left hh,indicator_of_mem (show r ∈ Iio (1:ℝ) from hh),
      show r^d = r^(k+1) by rw [h],pow_one,pow_succ]
    ring
  rw [ite_eq_right hh,indicator_of_notMem (show r ∉ Iio (1:ℝ) from hh)]
  ring

theorem weighted_moment (hd : d = k+1) (hk : 0 < k) (hn : ‖n‖ = 1)
    (hj : Measurable W) (hW : ∀ t ∈ Ico (0:ℝ) 1, |W t| ≤ K) :
    (∫ x, moment W n x) = radialMass d W * (2 * omega k) := by
  have he : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  let : Nontrivial (Body d) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (Body d))
  rw [NonLocalLib.Kernel.Angular.polar _ _ (moment_integrable hj hW n),
    show finrank ℝ (Body d) - 1 = k by omega,← cosine_normalization he hk hn,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (moment_ray hd W n))

#print axioms moment_integrable
#print axioms moment_ray
#print axioms weighted_moment

end NonLocalLib.Kernel.Slicing

module
public import NonLocalLib.Kernel.UnitSecants
public import NonLocalLib.Kernel.SurfaceArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the two roots on almost every chord of a sphere
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem two_hits (he : ‖e‖ = 1) (z : Screen e) (hz : ‖z‖ < 1) :
    encounters e (sphere (0:E) 1) z = 2 := by
  let r := Real.sqrt (1-‖z‖^2)
  have h0 : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hr : 0 < r := Real.sqrt_pos.mpr h0
  have hr' : r^2 = 1-‖z‖^2 := Real.sq_sqrt h0.le
  have hc : chord (sphere (0:E) 1) e z = (↑({r,-r} : Finset ℝ) : Set ℝ) := by
    ext t
    simp only [meeting_sphere he,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    rw [← sq_eq_sq_iff_eq_or_eq_neg,hr']
    constructor <;> intro h <;> linarith
  rw [encounters,hc,Measure.count_apply_finset]
  simp [show r ≠ -r by linarith]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem no_hits (he : ‖e‖ = 1) (z : Screen e) (hz : 1 < ‖z‖) :
    encounters e (sphere (0:E) 1) z = 0 := by
  have hc : chord (sphere (0:E) 1) e z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    have h := (meeting_sphere he z t).mp ht
    nlinarith [sq_nonneg t]
  rw [encounters,hc,measure_empty]

theorem sphere_count (hd : finrank ℝ E = k+1) (hk : 0 < k) (he : ‖e‖ = 1) :
    total e (sphere (0:E) 1) = normalFactor k := by
  have hf := dim_screen he
  have hd' : finrank ℝ (Screen e) = k := by omega
  let : Nontrivial (Screen e) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (Screen e))
  have hz : ∀ᵐ z : Screen e ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not,sphere,dist_zero_right] using
      (volume : Measure (Screen e)).addHaar_sphere 0 1
  have hc : encounters e (sphere (0:E) 1) =ᵐ[volume]
      (ball (0:Screen e) 1).indicator (fun _ => 2) := by
    filter_upwards [hz] with z h
    rcases lt_or_gt_of_ne h with l|g
    · rw [two_hits he z l,indicator_of_mem (mem_ball_zero_iff.mpr l)]
    rw [no_hits he z g,indicator_of_notMem (mt mem_ball_zero_iff.mp (not_lt.mpr g.le))]
  rw [total,lintegral_congr_ae hc,lintegral_indicator measurableSet_ball,setLIntegral_const,
    normalFactor,← omega_eq hd',ENNReal.ofReal_mul zero_le_two,measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  norm_num

#print axioms two_hits
#print axioms no_hits
#print axioms sphere_count

end NonLocalLib.Kernel.Slicing

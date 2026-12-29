module
public import NonLocalLib.Kernel.PhaseDirection
public import NonLocalLib.Kernel.BulkScalar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibration of the capped quadratic density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {U : Set (Body d)} {q ξ : Body d} {ε : ℝ}
    {u v : Body d → ℝ} {G F : Body d → Body d}

theorem capped_concave : ConcaveOn ℝ (Ici (0:ℝ)) capped := by
  refine ⟨convex_Ici _,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [capped,smul_eq_mul]
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans_eq (by simpa using hab)

theorem capped_continuous : Continuous capped := continuous_id.min continuous_const

theorem capped_law : Potential capped 1 1 := by
  refine ⟨capped_continuous.measurable,by simp [capped],one_pos,one_pos,
    fun _ _ _ _ h => min_le_min h le_rfl,?_,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one' ℝ))] with t ht ht'
    rw [capped,min_eq_left (le_of_lt ht'),div_self (ne_of_gt ht)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact (min_eq_right ht).symm

theorem unit_moment (d : ℕ) : radialMass d unitWeight = 1 / (d+1:ℝ) := by
  have he : radialMass d unitWeight = ∫ t in Ioo (0:ℝ) 1, t^d := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    simp [unitWeight]
  rw [he,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow]
  simp

#print axioms capped_concave
#print axioms capped_continuous
#print axioms capped_law
#print axioms unit_moment

end NonLocalLib.Kernel.PhaseField

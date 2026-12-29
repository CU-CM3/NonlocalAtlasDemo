module
public import NonLocalLib.Kernel.SliceCells
public import NonLocalLib.Kernel.PlaneParallel
public import NonLocalLib.Kernel.Angular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second radial moment of an arbitrary Euclidean unit ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module

theorem unit_pow (k : ℕ) : (∫ t in Ioo (0:ℝ) 1, t^k) = ((k:ℝ)+1)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp [one_div]

theorem cutoff_pow (k l : ℕ) :
    (∫ t in Ioi (0:ℝ), t^k * (if t < 1 then t^l else 0)) = (((k+l:ℕ):ℝ)+1)⁻¹ := by
  have h (t : ℝ) : t^k * (if t < 1 then t^l else 0) =
      (Iio (1:ℝ)).indicator (fun u => u^(k+l)) t := by
    by_cases ht : t < 1 <;> simp [Set.indicator,ht,pow_add]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,unit_pow]

theorem radial_ball [Nontrivial E] :
    (∫ z in ball (0:E) 1, ‖z‖^2) =
      (finrank ℝ E:ℝ) * volume.real (ball (0:E) 1) / ((finrank ℝ E:ℝ)+2) := by
  have hh : 0 < finrank ℝ E := finrank_pos
  have he : finrank ℝ E - 1 + 2 = finrank ℝ E + 1 := by omega
  let f : ℝ → ℝ := fun t => if t < 1 then t^2 else 0
  have h : (ball (0:E) 1).indicator (fun z : E => ‖z‖^2) = fun z => f ‖z‖ := by
    ext z
    simp [Set.indicator,f]
  rw [← integral_indicator measurableSet_ball,h,integral_fun_norm_addHaar volume f]
  simp only [smul_eq_mul,nsmul_eq_mul,f]
  rw [cutoff_pow,he,Nat.cast_add,Nat.cast_one]
  ring

theorem chord_ball [Nontrivial E] :
    (∫ z in ball (0:E) 1, 1-‖z‖^2) =
      2 * volume.real (ball (0:E) 1) / ((finrank ℝ E:ℝ)+2) := by
  have h₁ : IntegrableOn (fun _ : E => (1:ℝ)) (ball 0 1) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have h₂ : IntegrableOn (fun z : E => ‖z‖^2) (ball 0 1) volume :=
    ((show Continuous (fun z : E => ‖z‖^2) by fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
      ball_subset_closedBall
  rw [integral_sub h₁ h₂,setIntegral_const,smul_eq_mul,radial_ball]
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem dim_screen (he : ‖e‖ = 1) :
    1 + finrank ℝ (Screen e) = finrank ℝ E := by
  have hp := (ℝ ∙ e).finrank_add_finrank_orthogonal
  rwa [finrank_span_singleton (norm_pos_iff.mp (he.symm ▸ zero_lt_one : 0 < ‖e‖))] at hp

#print axioms unit_pow
#print axioms cutoff_pow
#print axioms radial_ball
#print axioms chord_ball
#print axioms dim_screen

end NonLocalLib.Kernel.Slicing

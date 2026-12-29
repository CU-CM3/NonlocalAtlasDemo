module
public import NonLocalLib.Application.P19TestLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Distributional derivative across a single cut
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {n : E} {φ : E → ℝ}

def positiveSide (n : E) := {x : E | 0 < ⟪n,x⟫}

omit [FiniteDimensional ℝ E] in
theorem positive_measurable (n : E) : MeasurableSet (positiveSide n) :=
  (isOpen_lt continuous_const (show Continuous (fun x : E => ⟪n,x⟫) by fun_prop)).measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem step_derivative (he : ‖e‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (n : E) (z : Screen e) :
    (∫ t, (positiveSide n).indicator (slopeAt φ e) (point e z t)) =
      (if 0 < ⟪n,e⟫ then -1 else if ⟪n,e⟫ < 0 then 1 else 0) *
        φ (crossing e n 0 z) := by
  obtain ⟨hd,hi,hb,ht⟩ := test_on_line he hφ hc z
  let a := (0-⟪n,z.val⟫)/⟪n,e⟫
  have h : (fun t => (positiveSide n).indicator (slopeAt φ e) (point e z t)) =
      {t : ℝ | 0 < ⟪n,z.val⟫ + t*⟪n,e⟫}.indicator (fun t => slopeAt φ e (point e z t)) := by
    funext t
    simp only [positiveSide,indicator,mem_ofPred_eq,inner_point]
  rw [h]
  rcases lt_trichotomy 0 ⟪n,e⟫ with hp|hp|hp
  · have hh : {t : ℝ | 0 < ⟪n,z.val⟫ + t*⟪n,e⟫} = Ioi a := by
      ext t
      rw [mem_ofPred_eq,mem_Ioi]
      unfold a
      rw [div_lt_iff₀ hp]
      constructor <;> intro h <;> linarith
    rw [hh,integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi.integrableOn ht,
      ite_eq_left hp,zero_sub,neg_one_mul]
    rfl
  · have hh := integral_of_hasDerivAt_of_tendsto hd hi hb ht
    rw [← hp]
    by_cases hy : 0 < ⟪n,z.val⟫ <;> simp [hy,hh]
  · have hh : {t : ℝ | 0 < ⟪n,z.val⟫ + t*⟪n,e⟫} = Iio a := by
      ext t
      change 0 < ⟪n,z.val⟫ + t*⟪n,e⟫ ↔ t < (0-⟪n,z.val⟫)/⟪n,e⟫
      rw [lt_div_iff_of_neg hp]
      constructor <;> intro h <;> linarith
    rw [hh,integral_indicator measurableSet_Iio,← integral_Iic_eq_integral_Iio,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi.integrableOn hb,
      ite_eq_right hp.not_gt,ite_eq_left hp,sub_zero,one_mul]
    rfl

#print axioms positive_measurable
#print axioms step_derivative

end NonLocalLib.Application.P19.IntegralGeometry

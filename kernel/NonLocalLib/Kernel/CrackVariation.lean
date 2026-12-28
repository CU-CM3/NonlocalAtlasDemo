module

public import NonLocalLib.Kernel.SliceMotion
public import NonLocalLib.Kernel.BondCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Total displacement across translated bonds on the ambient space -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


structure Field (U : Set (Body d)) (w : Body d → ℝ) (M : ℝ) : Prop where
  openSet : IsOpen U
  bounded : Bornology.IsBounded U
  measurable : Measurable w
  nonneg : 0 ≤ M
  bound : ∀ᵐ x, |w x| ≤ M
  outside : ∀ x ∉ U, w x = 0

def changeAt (w : Body d → ℝ) (z x : Body d) := |w (x+z)-w x|

def variation (w : Body d → ℝ) (z : Body d) := ∫ x, changeAt w z x

variable (hw : Field U w M)
include hw

theorem Field.integrable : Integrable w := by
  have hf := hw.bounded.measure_lt_top (μ := volume)
  apply ((integrableOn_const (C := M) hf.ne).integrable_indicator hw.openSet.measurableSet).mono'
    hw.measurable.aestronglyMeasurable
  filter_upwards [hw.bound] with x hx
  by_cases h : x ∈ U
  · simpa [Set.indicator,h,Real.norm_eq_abs] using hx
  simp [Set.indicator,h,hw.outside x h]

theorem Field.square : Square w := by
  refine ⟨hw.measurable,?_⟩
  apply (hw.integrable.abs.const_mul M).mono' (hw.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards [hw.bound] with x hx
  change ‖w x ^ 2‖ ≤ M * |w x|
  rw [Real.norm_eq_abs,abs_pow,sq]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem Field.integrable_change (z : Body d) : Integrable (changeAt w z) :=
  ((hw.integrable.comp_add_right z).sub hw.integrable).abs

theorem Field.change_bound (z : Body d) :
    ∀ᵐ x, changeAt w z x ≤ 2*M := by
  have h : ∀ᵐ x, |w (x+z)| ≤ M := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hw.bound
  filter_upwards [hw.bound,h] with x hx hy
  exact (abs_sub _ _).trans (by linarith)

theorem Field.square_cost (z : Body d) :
    shift univ w z ≤ 2*M * variation w z := by
  rw [variation,← integral_const_mul]
  apply integral_mono_ae (hw.square.integrable MeasurableSet.univ z)
    ((hw.integrable_change z).const_mul (2*M))
  filter_upwards [hw.change_bound z] with x hx
  change increment univ w z x ^ 2 ≤ 2*M*changeAt w z x
  simp only [increment,mem_univ,and_self,ite_true]
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem Field.variation_add (z t : Body d) :
    variation w (z+t) ≤ variation w z + variation w t := by
  have hi := (hw.integrable_change t).comp_add_right z
  unfold variation
  rw [← integral_add_right_eq_self (changeAt w t) z,← integral_add (hw.integrable_change z) hi]
  apply integral_mono (hw.integrable_change _) ((hw.integrable_change z).add hi)
  intro x
  simp only [Pi.add_apply,changeAt,← add_assoc]
  rw [add_comm (|w (x+z)-w x|)]
  exact abs_sub_le _ _ _

omit hw in
theorem variation_neg (z : Body d) : variation w (-z) = variation w z := by
  unfold variation
  rw [← integral_add_right_eq_self (changeAt w (-z)) z]
  apply integral_congr_ae
  filter_upwards with x
  simp [changeAt,abs_sub_comm]

#print axioms Field.integrable
#print axioms Field.square
#print axioms Field.integrable_change
#print axioms Field.change_bound
#print axioms Field.square_cost
#print axioms Field.variation_add
#print axioms variation_neg
end NonLocalLib.Kernel.FractureScale

module

public import NonLocalLib.Kernel.CrackVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Counting outgoing and incoming increments of the zero extension -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


def internal (U : Set (Body d)) (w : Body d → ℝ) (z : Body d) :=
  ∫ x in U, changeAt w z x

theorem change_nonneg (w : Body d → ℝ) (z x : Body d) : 0 ≤ changeAt w z x := abs_nonneg _

theorem variation_nonneg (w : Body d → ℝ) (z : Body d) : 0 ≤ variation w z :=
  integral_nonneg (change_nonneg _ _)

theorem internal_nonneg (U : Set (Body d)) (w : Body d → ℝ) (z : Body d) :
    0 ≤ internal U w z := integral_nonneg (change_nonneg _ _)

variable (hw : Field U w M)
include hw

theorem Field.reverse (z : Body d) :
    variation w z ≤ internal U w z + internal U w (-z) := by
  let F (t : Body d) := U.indicator (changeAt w t)
  have hi (t : Body d) : Integrable (F t) :=
    (hw.integrable_change t).indicator hw.openSet.measurableSet
  have he (t : Body d) : internal U w t = ∫ x, F t x :=
    (integral_indicator hw.openSet.measurableSet).symm
  rw [he,he,← integral_add_right_eq_self (F (-z)) z,
    ← integral_add (hi z) ((hi (-z)).comp_add_right z)]
  apply integral_mono (hw.integrable_change z) ((hi z).add ((hi (-z)).comp_add_right z))
  intro x
  have h₁ (t y : Body d) : 0 ≤ F t y := indicator_nonneg (fun _ _ => abs_nonneg _) _
  change changeAt w z x ≤ F z x + F (-z) (x+z)
  by_cases hx : x ∈ U
  · exact (Set.indicator_of_mem hx _).symm.trans_le (le_add_of_nonneg_right (h₁ _ _))
  by_cases hy : x+z ∈ U
  · have heq : changeAt w z x = F (-z) (x+z) := by
      simp [F,hy,changeAt,abs_sub_comm]
    exact heq.trans_le (le_add_of_nonneg_left (h₁ _ _))
  simp [F,changeAt,hx,hy,hw.outside _ hx,hw.outside _ hy]

theorem Field.meas_change : Measurable (Function.uncurry (changeAt w)) :=
  continuous_abs.measurable.comp ((hw.measurable.comp (measurable_snd.add measurable_fst)).sub
    (hw.measurable.comp measurable_snd))

theorem Field.var_meas : Measurable (variation w) :=
  (StronglyMeasurable.integral_prod_right hw.meas_change.stronglyMeasurable).measurable

theorem Field.internal_meas : Measurable (internal U w) :=
  (StronglyMeasurable.integral_prod_right (ν := volume.restrict U)
    hw.meas_change.stronglyMeasurable).measurable

theorem Field.var_max (z : Body d) : variation w z ≤ 2 * ∫ x, |w x| := by
  have h₀ := hw.integrable.abs
  have h := integral_mono (hw.integrable_change z) ((h₀.comp_add_right z).add h₀)
    (fun x => abs_sub (w (x+z)) (w x))
  change variation w z ≤ ∫ x, |w (x+z)| + |w x| at h
  rw [integral_add (h₀.comp_add_right z) h₀,
    integral_add_right_eq_self (fun x => |w x|) z] at h
  linarith

theorem Field.var_int (hA : volume A ≠ ∞) {g : Body d → Body d} (hg : Measurable g) :
    IntegrableOn (fun ξ => variation w (g ξ)) A := by
  apply (integrableOn_const (C := 2 * ∫ x, |w x|) hA).mono'
    (hw.var_meas.comp hg).aestronglyMeasurable
  filter_upwards with ξ
  simpa [Real.norm_eq_abs,abs_of_nonneg (variation_nonneg _ _)] using hw.var_max (g ξ)

theorem Field.internal_int (hA : volume A ≠ ∞) {g : Body d → Body d} (hg : Measurable g) :
    IntegrableOn (fun ξ => internal U w (g ξ)) A := by
  refine (hw.var_int hA hg).mono' (hw.internal_meas.comp hg).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (internal_nonneg _ _ _)]
  exact setIntegral_le_integral (hw.integrable_change _) (.of_forall (change_nonneg _ _))

#print axioms change_nonneg
#print axioms variation_nonneg
#print axioms internal_nonneg
#print axioms Field.reverse
#print axioms Field.meas_change
#print axioms Field.var_meas
#print axioms Field.internal_meas
#print axioms Field.var_max
#print axioms Field.var_int
#print axioms Field.internal_int
end NonLocalLib.Kernel.FractureScale

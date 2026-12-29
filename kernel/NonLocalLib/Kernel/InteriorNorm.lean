module
public import NonLocalLib.Kernel.InteriorDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local L¹ estimate from bounded smooth probes without a prescribed Borel representative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

theorem interior_norm (ho : IsOpen D) (hf : Integrable f volume)
    (h : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ z, |φ z| ≤ 1) → |∫ z, f z * φ z| ≤ K) :
    (∫ z in D, ‖f z‖) ≤ 2*K := by
  let A := {z | 0 ≤ hf.aemeasurable.mk f z}
  have ha : MeasurableSet A := measurableSet_le measurable_const hf.aemeasurable.measurable_mk
  have hh := interior_subsets ho ha hf h
  have hg := interior_subsets ho ha.compl hf h
  rw [← integral_indicator (ho.measurableSet.inter ha)] at hh
  rw [← integral_indicator (ho.measurableSet.inter ha.compl)] at hg
  have he : D.indicator (fun z => ‖f z‖) =ᵐ[volume]
      (fun z => (D ∩ A).indicator f z - (D ∩ Aᶜ).indicator f z) := by
    filter_upwards [hf.aemeasurable.ae_eq_mk] with z hz
    have hx : z ∈ A ↔ 0 ≤ f z := by rw [hz]; rfl
    by_cases hy : z ∈ D
    · by_cases hs : 0 ≤ f z
      · simp [hy,hx,hs,abs_of_nonneg]
      simp [hy,hx,hs,abs_of_neg (lt_of_not_ge hs)]
    simp [hy]
  rw [← integral_indicator ho.measurableSet,integral_congr_ae he,
    integral_sub (hf.indicator (ho.measurableSet.inter ha))
      (hf.indicator (ho.measurableSet.inter ha.compl))]
  exact (sub_le_sub (abs_le.mp hh).2 (abs_le.mp hg).1).trans_eq (by ring)

#print axioms interior_norm

end NonLocalLib.Kernel.Slicing

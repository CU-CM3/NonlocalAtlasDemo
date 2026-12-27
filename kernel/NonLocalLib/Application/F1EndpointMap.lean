module

public import NonLocalLib.Application.F1EndpointRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A midpoint change of variables on the actual product measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable (D : Region E)

theorem half (hX : X ∈ D.Q) {A : Set E} (hA : MeasurableSet A) :
    D.μ (mid X ⁻¹' A) ≤ ENNReal.ofReal ((2:ℝ)^finrank ℝ E) * D.μ A := by
  have m : Measurable (mid X) := by simp only [funext (mid_eval X)]; fun_prop
  rw [μ,Measure.restrict_apply (hA.preimage m),Measure.restrict_apply hA]
  have h : AffineMap.homothety X (1/2:ℝ) '' (mid X ⁻¹' A ∩ D.Q) ⊆ A ∩ D.Q := by
    rintro _ ⟨Y,⟨e,hY⟩,rfl⟩
    exact ⟨e,D.contract hX hY ⟨by norm_num,by norm_num⟩⟩
  apply le_trans _ (mul_le_mul_right (measure_mono h) _)
  rw [Measure.addHaar_image_homothety,abs_of_pos (by positivity),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_pow]
  simp

def first (u : E × E) := (u.1,mid u.1 u.2)

theorem first_m : Measurable (first (E := E)) := by
  unfold first
  simp only [mid_eval]
  fun_prop

def pairs : Measure (E × E) := D.μ.prod D.μ

instance : IsProbabilityMeasure D.pairs := by unfold pairs; infer_instance

theorem first_bound :
    Measure.map first D.pairs ≤ ENNReal.ofReal ((2:ℝ)^finrank ℝ E) • D.pairs := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply first_m hA,smul_apply,smul_eq_mul,pairs,
    Measure.prod_apply (hA.preimage first_m),Measure.prod_apply hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [D.support] with X hX
  exact D.half hX (hA.preimage (measurable_const.prodMk measurable_id))

end Region

end NonLocalLib.Application.F1.Endpoint

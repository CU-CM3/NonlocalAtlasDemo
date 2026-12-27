module

public import NonLocalLib.Application.N4MeshShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable bound uniform in the subdivision
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


def envelope (s p A B h : ℝ) (z : E) :=
  min (radial (exponent E (2*s)) z * (4*(A*h^2)))
      (B * gain p (exponent E (2*s)) z)

def bound (μ : Measure E) (s p A B h : ℝ) :=
  A*h^2 + ∫ z, envelope s p A B h z ∂μ

omit [Nontrivial E] in
theorem envelope_meas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s p A B h : ℝ) :
    Measurable (envelope s p A B h : E → ℝ) := by
  unfold envelope gain radial
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem envelope_bound (hA : 0 ≤ A) (hB : 0 ≤ B) (s p h : ℝ) (z : E) :
    ‖envelope s p A B h z‖ ≤ B * gain p (exponent E (2*s)) z := by
  have hn : 0 ≤ envelope s p A B h z := le_min
    (mul_nonneg (rad_nn _ _) (by positivity)) (mul_nonneg hB (gain_pos _ _ _))
  rw [Real.norm_of_nonneg hn]
  exact min_le_right _ _

theorem majorant (μ : Measure E) [μ.IsAddHaarMeasure] (hs : 0 < s) (hp : 2*s < p) (B : ℝ) :
    Integrable (fun z => B * gain p (exponent E (2*s)) z) μ :=
  (gain_int μ (by unfold exponent;linarith) (by unfold exponent;linarith)).const_mul _

theorem bound_lim (μ : Measure E) [μ.IsAddHaarMeasure] (hs : 0 < s) (hp : 2*s < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (bound μ s p A B) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => A*h^2) (𝓝 0) (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (t.pow 2).const_mul A
  have hc : Tendsto (fun h => ∫ z, envelope s p A B h z ∂μ)
      (𝓝 0) (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _
      _ (majorant μ hs hp B)
    · refine Eventually.of_forall fun z => ?_
      have hz := ((ht.const_mul 4).const_mul (radial (exponent E (2*s)) z)).min
        (tendsto_const_nhds (x := B * gain p (exponent E (2*s)) z))
      rw [mul_zero,mul_zero,min_eq_left (mul_nonneg hB (gain_pos _ _ _))] at hz
      exact hz
    · exact Eventually.of_forall fun h => (envelope_meas E _ _ _ _ h).aestronglyMeasurable
    · exact Eventually.of_forall fun h => Eventually.of_forall (envelope_bound hA hB _ _ h)
  rw [integral_zero] at hc
  have t := ht.add hc
  rw [zero_add] at t
  exact t

end NonLocalLib.Application.N4.Conforming

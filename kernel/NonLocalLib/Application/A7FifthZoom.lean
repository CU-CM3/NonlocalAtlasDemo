module

public import NonLocalLib.Application.A7FifthFrequencyGap
public import NonLocalLib.Application.A7FifthEnvelope
public import NonLocalLib.Application.A7Profiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The low-frequency window and its rescaled limit

Expansion is the quotient form of the little-o assumption at zero.
Here A refers to cycles per unit length, before the conversion to
angular frequency in the differential equation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

def Expansion (J : X → ℝ) (a A : ℝ) :=
  Tendsto (fun ξ => loss J ξ / ‖ξ‖ ^ a) (𝓝[≠] (0:X)) (𝓝 A)

def zoom (a t : ℝ) := t ^ a⁻¹

theorem zoom_pos (a : ℝ) (ht : 0 < t) : 0 < zoom a t := Real.rpow_pos_of_pos ht _

theorem zoom_large (ha : 0 < a) : Tendsto (zoom a) atTop atTop :=
  tendsto_rpow_atTop (inv_pos.mpr ha)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem zoom_zero (ha : 0 < a) (ξ : X) :
    Tendsto (fun t => (zoom a t)⁻¹ • ξ) atTop (𝓝 0) := by
  simpa using (zoom_large ha).inv_tendsto_atTop.smul_const ξ

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem zoom_power (ha : 0 < a) (ht : 0 < t) (ξ : X) :
    ‖(zoom a t)⁻¹ • ξ‖ ^ a * t = ‖ξ‖ ^ a := by
  have hp : 0 < zoom a t := zoom_pos a ht
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    Real.mul_rpow (inv_pos.mpr hp).le (norm_nonneg _),Real.inv_rpow hp.le,
    zoom,← Real.rpow_mul ht.le,inv_mul_cancel₀ ha.ne',Real.rpow_one]
  field_simp

theorem Expansion.small (g : Expansion J a A) (hA : 0 < A) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : X, ξ ≠ 0 → ‖ξ‖ < r →
      A/2 * ‖ξ‖ ^ a ≤ loss J ξ := by
  unfold Expansion at g
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (g (Ici_mem_nhds (half_lt_self hA)))
  refine ⟨r,hr,fun ξ hx hξ => ?_⟩
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) a)).mp
    (he (show ξ ∈ Metric.ball (0:X) r ∩ ({0}ᶜ : Set X) from ⟨by simpa using hξ,hx⟩))

theorem Expansion.scaled (g : Expansion J a A) (ha : 0 < a) (hx : ξ ≠ 0) :
    Tendsto (fun t => loss J ((zoom a t)⁻¹ • ξ) * t) atTop (𝓝 (A * ‖ξ‖ ^ a)) := by
  have hz : Tendsto (fun t => (zoom a t)⁻¹ • ξ) atTop (𝓝[≠] (0:X)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨zoom_zero ha ξ,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact smul_ne_zero (inv_ne_zero (zoom_pos a ht).ne') hx
  unfold Expansion at g
  apply ((g.comp hz).mul_const (‖ξ‖ ^ a)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h0 := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero (zoom_pos a ht).ne') hx)
  simp only [Function.comp_apply]
  rw [← zoom_power ha ht ξ,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos h0 a).ne']

#print axioms Expansion.small
#print axioms Expansion.scaled

end NonLocalLib.Application.A7.Fifth

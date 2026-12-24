module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.ProcessZone
import Mathlib.Tactic.FieldSimp

/-!
# Process zone for the vector cohesive law
-/

@[expose] public section

open MeasureTheory Set NonLocalLib.Kernel.ProcessZone
open scoped ENNReal

noncomputable section

namespace NonLocalLib.Application.P19

variable {d : ℕ}

/-- After the change of variable y = x + εξ, the scaled amplitude
tests the critical threshold without division on the diagonal. -/
def amplitude (ε : ℝ) (S : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ :=
  Real.sqrt (ε * ‖z.2‖) * |S z|

-- claim: P19-t4-1@1
/-- Theorem 4.1, (4.5), and §6.7, (6.107)–(6.113). At any given time
derive the process-zone volume with the stated factor 1/2 from the
weighted potential budget and monotonicity of the cohesive law.
Here ν is the supplied normalized bond measure in scaled coordinates,
S is the corresponding measurable strain and the budget bounds ε
times the potential by ε C(t)/2. Constructing the strain from an
evolution and proving that upstream budget are separate steps. -/
theorem zoneVolume {D : Set (Space d)} {ε C r m θ : ℝ}
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (S : Space d × Space d → ℝ) (hS : Measurable S)
    (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 0)) (hr : 0 ≤ r)
    (hc : 0 < f (r ^ 2)) (hm : 0 < m) (hθ : 0 < θ)
    (hb : (∫⁻ x in D, ∫⁻ ξ, ENNReal.ofReal
      (m * f (amplitude ε S (x, ξ) ^ 2)) ∂ν) ≤ ENNReal.ofReal (ε * C / 2)) :
    (volume.restrict D) {x | ENNReal.ofReal θ <
      ν {ξ | r < amplitude ε S (x, ξ)}} ≤
      ENNReal.ofReal (ε * C / (2 * θ * m * f (r ^ 2))) := by
  let A := {z | r < amplitude ε S z}
  have ha : Measurable (amplitude ε S) := by
    unfold amplitude
    apply Measurable.mul
    · exact (measurable_snd.norm.const_mul ε).sqrt
    · simpa only [Real.norm_eq_abs] using hS.norm
  have hA : MeasurableSet A := measurableSet_lt measurable_const ha
  have hp := active_budget hA (mul_pos hm hc) (ν := ν)
    (E := fun x ξ => ENNReal.ofReal (m * f (amplitude ε S (x, ξ) ^ 2))) (by
      exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun ξ h =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hf (sq_nonneg r) (sq_nonneg _) (pow_le_pow_left₀ hr (le_of_lt h) 2)) hm.le)) hb
  have heq : ε * C / 2 / (m * f (r ^ 2)) / θ = ε * C / (2 * θ * m * f (r ^ 2)) := by
    field_simp
  rw [← heq]
  apply le_trans _ (area (measurable_active hA).aemeasurable hp hθ)
  apply measure_mono
  intro x hx
  change ENNReal.ofReal θ < active ν A x at hx
  exact hx.le

#print axioms zoneVolume

end NonLocalLib.Application.P19

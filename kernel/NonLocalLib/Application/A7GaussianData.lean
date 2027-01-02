module

public import NonLocalLib.Application.A7Mixture
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Concrete positive and signed data for the two profile tests
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open GaussianPacket

def datum (k : ℝ) : State ℝ := (base_integrable.const_mul k).toL1 _

theorem datum_ae (k : ℝ) : (datum k : ℝ → ℝ) =ᵐ[volume] fun x => k * base x :=
  (base_integrable.const_mul k).coeFn_toL1

theorem datum_integral (k : ℝ) : (∫ x, datum k x) = k := by
  rw [integral_congr_ae (datum_ae k),integral_const_mul,base_mass,mul_one]

theorem datum_norm (k : ℝ) : ‖datum k‖ = |k| := by
  rw [L1.norm_eq_integral_norm]
  have he : (fun x => ‖datum k x‖) =ᵐ[volume] fun x => |k| * base x := by
    filter_upwards [datum_ae k] with x hx
    rw [hx,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < base x from exp_pos _)]
  rw [integral_congr_ae he,integral_const_mul,base_mass,mul_one]

theorem datum_hat (k : ℝ) : Integrable (angular (⇑(datum k))) := by
  have he (ξ : ℝ) : wave (datum k) ξ = (k:ℂ) * (base ξ : ℂ) := by
    have hm : complexify (⇑(datum k)) =ᵐ[volume] fun x => (↑(k * base x) : ℂ) := by
      filter_upwards [datum_ae k] with x hx
      rw [complexify,hx]
    rw [wave,Real.fourier_congr_ae hm,transform_scalar,base_fourier]
  have hi : Integrable (wave (datum k)) := by
    rw [funext he]
    exact base_integrable.ofReal.const_mul _
  exact (integrable_comp_smul_iff volume (wave (datum k))
    (inv_ne_zero (by positivity : 2*π ≠ 0))).mpr hi

-- claim: A7-t5-1@2
/-- A positive continuous radial density on the real line outside all
positive-coefficient power expansions of (2). For a strictly positive
Gaussian datum (in the a.e. sense), the degenerate comparison fails
even with this additional restriction on the kernel. -/
theorem nonpower_example :
    Continuous law ∧ (∀ x, 0 < law x) ∧ Law law ∧
    (∀ a A : ℝ, 0 < a → a ≤ 2 → 0 < A → ¬angularExpansion law a A) ∧
    logExpansion law 0 ∧ (∀ᵐ x ∂volume, 0 < datum 1 x) ∧
    Integrable (angular (⇑(datum 1))) ∧ Tendsto (amplified law 0 (datum 1)) atTop atTop := by
  have hu : datum 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [datum_norm]; norm_num)
  refine ⟨law_continuous,law_positive,packet_law,no_power,packet_log,?_,datum_hat _,
    diverges packet_law (integrable_cycles (datum_hat _)) hu⟩
  filter_upwards [datum_ae 1] with x hx
  rw [hx,one_mul]
  exact exp_pos _

#print axioms nonpower_example

end NonLocalLib.Application.A7.Fifth

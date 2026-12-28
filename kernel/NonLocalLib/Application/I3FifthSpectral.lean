module

public import NonLocalLib.Application.I3MomentContinuation
public import NonLocalLib.Kernel.FractionalRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Sobolev tests and the distributional continuation theorem

Identify the Bessel realization of the fractional Laplacian with the
actual Fourier action used in the proof of I3, Theorem 1.2.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set X}

theorem regular (s : ℝ) (u : Data X) : MemSobolev (-(-s)) 2 (realize s u) := by
  rw [neg_neg]
  exact mem_realize s u

theorem coordinates (s : ℝ) (u : Data X) :
    Moment.data (regular s u) = u := by
  have eq : smulLeftCLM ℂ (bracket (-(-s))) (𝓕 (realize s u)) =
      Lp.toTemperedDistribution (Moment.data (regular s u)) :=
    Classical.choose_spec (memSobolev_iff_exists_smulLeftCLM_fourier.mp (regular s u))
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure X) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hi
  change Lp.toTemperedDistribution (Moment.data (regular s u)) = Lp.toTemperedDistribution u
  rw [← eq,neg_neg]
  change smulLeftCLM ℂ (fun ξ : X => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 (realize s u)) = _
  rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply,bessel_realize,
    Lp.fourier_toTemperedDistribution_eq,fourier_fourierInv_eq]

theorem pairing (hs : 0 ≤ s) (u : Data X) (φ : 𝓢(X,ℂ)) :
    realize (-s) (laplace s u) φ = fractional (regular s u) s φ := by
  have hf := congrArg (fun T : 𝓢'(X,ℂ) => 𝓕⁻ T) (realize_fourier (-s) (laplace s u))
  simp only [fourierInv_fourier_eq, neg_neg] at hf
  rw [hf,TemperedDistribution.fourierInv_apply,smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply,fractional]
  apply integral_congr_ae
  filter_upwards [laplace_ae hs u] with ξ hξ
  rw [hξ,SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),smul_eq_mul,smul_eq_mul]
  have e := congrArg (fun z : ℂ => z * u ξ * 𝓕⁻ φ ξ)
    (FractionalObservation.multiplier s ξ)
  simp only [weighted,regularized,Moment.spectrum,coordinates,bracket,power]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using e

#print axioms coordinates
#print axioms pairing

end NonLocalLib.Application.I3.Exterior

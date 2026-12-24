module

public import NonLocalLib.Application.N19Strong
public import NonLocalLib.Application.N19Modes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Layer estimate for the strong second derivative of the extension.
Take H = L²(Ω), with the Dirichlet eigenbasis b. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s y β δ : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

lemma at_height (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n) (hu : Resolves b e s f U)
    (hy : 0 < y) (exp : δ = β - 2 * (1 - 2 * s) - 1) :
    ‖y^β * ‖deriv (deriv U) y‖^2‖ ≤ verticalConstant s ^ 2 * ‖f‖^2 * y ^ (δ - 1) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have a := (parseval b (deriv (deriv U) y)).mul_left (y^β)
  have d := ((parseval b f).mul_left (verticalConstant s ^ 2)).mul_right (y ^ (δ - 1))
  rw [← a.tsum_eq,← d.tsum_eq]
  apply a.summable.tsum_le_tsum _ d.summable
  intro n
  rw [(second hs he hu hy).2]
  exact (le_abs_self _).trans (vertical_bound hs (he n) hy exp ⟪b n,f⟫)

-- claim: N19-t2-9@2
/-- The vertical assertion (2.43) in Theorem 2.9, also for a layer
touching zero. The derivatives are taken in H, before taking the norm.
The constant is independent of the endpoints, spectrum and load. -/
theorem layerEstimate [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [CompleteSpace H] (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z)
    (hd : 0 < δ) (exp : δ = β - 2 * (1 - 2 * s) - 1) :
    (∀ y > 0, DifferentiableAt ℝ U y ∧ DifferentiableAt ℝ (deriv U) y) ∧
    IntegrableOn (fun y => y^β * ‖deriv (deriv U) y‖^2) (Ioc a z) ∧
    (∫ y in Ioc a z, y^β * ‖deriv (deriv U) y‖^2) ≤
      (verticalConstant s ^ 2 / δ) * (z^δ - a^δ) * ‖f‖^2 := by
  have good : -1 < δ - 1 := by linarith
  have i : IntegrableOn (fun y => y ^ (δ - 1)) (Ioc a z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haz).mp
      (intervalIntegral.intervalIntegrable_rpow' good)
  have j := i.const_mul (verticalConstant s ^ 2 * ‖f‖^2)
  have meas : Measurable (fun y => y^β * ‖deriv (deriv U) y‖^2) := by
    have d := measurable_deriv (deriv U)
    fun_prop
  have bound : ∀ᵐ y ∂volume.restrict (Ioc a z),
      ‖y^β * ‖deriv (deriv U) y‖^2‖ ≤ verticalConstant s ^ 2 * ‖f‖^2 * y ^ (δ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact at_height hs he hu (ha.trans_lt hy.1) exp
  refine ⟨fun _ hy => ⟨(first hs he hu hy).1,(second hs he hu hy).1⟩,
    j.mono' meas.aestronglyMeasurable bound,?_⟩
  apply (le_abs_self _).trans
  apply (norm_integral_le_of_norm_le j bound).trans_eq
  rw [integral_const_mul,← intervalIntegral.integral_of_le haz,
    integral_rpow (Or.inl good),sub_add_cancel]
  ring

#print axioms layerEstimate
end NonLocalLib.Application.N19.Spectral

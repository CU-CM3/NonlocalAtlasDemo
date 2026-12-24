module

public import NonLocalLib.Kernel.RadialCommutation
public import NonLocalLib.Kernel.RadialExtension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Maximal Fourier multiplier graphs

The relation requires both input and output in the chosen weighted chart.
The symbol itself may be unbounded. An ordinary distributional derivative
is one example, with every Schwartz datum in its domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real Filter
open scoped SchwartzMap RealInnerProductSpace LineDeriv

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ → ℝ → ℝ}

/-- Domain and value are specified together by the almost-everywhere
product identity. No global boundedness is required. -/
def spectralGraph (m : E → ℂ) : Graph E where
  pairs := {
    carrier := {p | ⇑p.2 =ᵐ[volume] fun ξ => m ξ * p.1 ξ}
    zero_mem' := by
      change ⇑(0 : Data E) =ᵐ[volume] fun ξ => m ξ * (0 : Data E) ξ
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h
      simp
    add_mem' := by
      rintro ⟨u, v⟩ ⟨w, z⟩ (h : ⇑v =ᵐ[volume] fun ξ => m ξ * u ξ)
        (h' : ⇑z =ᵐ[volume] fun ξ => m ξ * w ξ)
      change ⇑(v + z) =ᵐ[volume] fun ξ => m ξ * (u + w) ξ
      filter_upwards [h, h', Lp.coeFn_add u w, Lp.coeFn_add v z] with ξ h₁ h₂ h₃ h₄
      rw [h₄, h₃, Pi.add_apply, Pi.add_apply, h₁, h₂, mul_add]
    smul_mem' := by
      rintro c ⟨u, v⟩ (h : ⇑v =ᵐ[volume] fun ξ => m ξ * u ξ)
      change ⇑(c • v) =ᵐ[volume] fun ξ => m ξ * (c • u) ξ
      filter_upwards [h, Lp.coeFn_smul c u, Lp.coeFn_smul c v] with ξ h₁ h₂ h₃
      rw [h₃, h₂, Pi.smul_apply, Pi.smul_apply, h₁, smul_eq_mul, smul_eq_mul, mul_left_comm]
  }
  single u v w h₁ h₂ := by
    change ⇑v =ᵐ[volume] fun ξ => m ξ * u ξ at h₁
    change ⇑w =ᵐ[volume] fun ξ => m ξ * u ξ at h₂
    exact Lp.ext (h₁.trans h₂.symm)

theorem spectral_preserved (m : E → ℂ) {n : E → ℂ} {N : ℝ}
    (hn : L2Multiplier.Bound N n) {u v : Data E}
    (huv : (spectralGraph m).holds u v) :
    (spectralGraph m).holds (L2Multiplier.op volume N n u) (L2Multiplier.op volume N n v) := by
  change ⇑v =ᵐ[volume] fun ξ => m ξ * u ξ at huv
  change ⇑(L2Multiplier.op volume N n v) =ᵐ[volume]
    fun ξ => m ξ * L2Multiplier.op volume N n u ξ
  filter_upwards [huv, hn.apply_ae u, hn.apply_ae v] with ξ hx hu hv
  rw [hv, hu, hx, mul_left_comm]

theorem spectral_commutation (h : Shrinking E K) (m : E → ℂ) :
    Commuting K (spectralGraph m) (spectralGraph m) := by
  refine ⟨?_, fun _ he _ _ h₀ => spectral_preserved m (local_bound he) h₀⟩
  filter_upwards [h] with δ hk
  exact fun _ he _ _ h₀ => spectral_preserved m (nonlocal_bound hk.1 he) h₀

/-- The unscaled symbol at the same input and output order. -/
def rawDerivative (e ξ : E) : ℂ := Complex.I * (localCycles e ξ : ℂ)

/-- Every point of this graph encodes the actual distributional derivative. -/
theorem graph_derivative (t : ℝ) (e : E) {u v : Data E}
    (h : (spectralGraph (rawDerivative e)).holds u v) :
    realize t v = ∂_{e} (realize t u) := by
  change ⇑v =ᵐ[volume] fun ξ => rawDerivative e ξ * u ξ at h
  suffices hf : 𝓕 (realize t v) = 𝓕 (∂_{e} (realize t u)) by
    simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(E, ℂ) => 𝓕⁻ f) hf
  rw [realize_fourier, fourier_lineDerivOp_eq, realize_fourier]
  ext φ
  have hs (c : ℂ) (T : 𝓢'(E, ℂ)) : (c • T) φ = c * T φ := rfl
  simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, hs, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    rawDerivative, localCycles, real_inner_smul_right, real_inner_comm e ξ]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem test_derivative_mem (t : ℝ) (e : E) (f : 𝓢(E, ℂ)) :
    (spectralGraph (rawDerivative e)).holds (testData t f) (testData t (∂_{e} f)) := by
  change ⇑(testData t (∂_{e} f)) =ᵐ[volume] fun ξ => rawDerivative e ξ * testData t f ξ
  filter_upwards [testData_ae t (∂_{e} f), testData_ae t f] with ξ h₁ h₂
  rw [h₁, h₂, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_lineDerivOp_eq, rawDerivative, localCycles,
    real_inner_smul_right, real_inner_comm ξ e]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The maximal domain is dense at every order. -/
theorem derivative_domain_dense (e : E) :
    Dense {u | ∃ v, (spectralGraph (rawDerivative e)).holds u v} := by
  intro u
  refine closure_mono ?_ (testData_dense 1 u)
  rintro _ ⟨f, rfl⟩
  exact ⟨_, test_derivative_mem 1 e f⟩

end NonLocalLib.Kernel.RadialDerivative

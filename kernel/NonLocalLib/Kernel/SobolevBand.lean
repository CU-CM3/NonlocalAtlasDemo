module

public import NonLocalLib.Kernel.SobolevCut
public import NonLocalLib.Kernel.L1Inversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Inversion on a bounded band

Testing against real compactly supported smooth functions identifies
the Hilbert inverse with pointwise Fourier inversion. On a finite band
every point evaluation is uniformly bounded on the spectral unit ball.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

theorem inv_ae {v : Data E} (hi : Integrable (⇑v) volume) :
    ⇑(𝓕⁻ v : Data E) =ᵐ[volume] 𝓕⁻ (⇑v : E → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (L1Inversion.inverse_continuous hi).locallyIntegrable
  intro q hq hqc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ q) := hqc.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ q) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
    (μ := volume) (ν := volume) continuous_fourierChar (continuous_inner.neg)
    φ.integrable hi
  have hl : (-innerₗ E).flip = -innerₗ E := by
    ext u w
    exact congrArg Neg.neg (real_inner_comm _ _)
  rw [hl] at he
  calc
    _ = ((𝓕⁻ v : Data E) : 𝓢'(E, ℂ)) φ := by simp [φ]
    _ = ∫ ξ, 𝓕⁻ φ ξ • v ξ := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, φ x • 𝓕⁻ (⇑v : E → ℂ) x := by
      simp_rw [SchwartzMap.fourierInv_coe]
      exact he
    _ = _ := by simp [φ]

def bandPhase (x ξ : E) := conj (Complex.exp (((2*π*inner ℝ ξ x : ℝ) : ℂ)*Complex.I))

omit [FiniteDimensional ℝ E] in
theorem phase_bound (x : E) : L2Multiplier.Bound 1 (bandPhase x) where
  nonneg := zero_le_one
  measurable := by unfold bandPhase; fun_prop
  le ξ := by rw [bandPhase,RCLike.norm_conj,Complex.norm_exp_ofReal_mul_I]

theorem band_probe (hW : MeasurableSet W) (hf : volume W ≠ ∞) :
    ∃ (v : E → Data E) (c : ℝ), 0 ≤ c ∧ (∀ x, ‖v x‖ ≤ c) ∧
      ∀ u : Data E, ⇑(𝓕⁻ (cut W u) : Data E) =ᵐ[volume]
        fun x => inner ℂ (v x) u := by
  let g : Data E := indicatorConstLp 2 hW hf (1 : ℂ)
  have hg : ⇑g =ᵐ[volume] W.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  let v : E → Data E := fun x => L2Multiplier.op volume 1 (bandPhase x) g
  refine ⟨v,‖g‖,norm_nonneg _,?_,?_⟩
  · intro x
    exact (ContinuousLinearMap.le_of_opNorm_le _ ((phase_bound x).op_norm volume) g).trans
      (le_of_eq (one_mul _))
  intro u
  have hi : Integrable (⇑(cut W u)) volume := by
    apply ((Lp.memLp g).integrable_mul (Lp.memLp u)).congr
    filter_upwards [hg,cut_ae hW u] with ξ hh he
    by_cases hz : ξ ∈ W <;> simp [he,hh,hz]
  apply (inv_ae hi).trans
  filter_upwards with x
  rw [Real.fourierInv_eq',L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg,cut_ae hW u,(phase_bound x).apply_ae g] with ξ hh he hv
  change v x ξ = bandPhase x ξ * g ξ at hv
  by_cases hz : ξ ∈ W <;>
    simp [he,hh,hz,hv,bandPhase,RCLike.inner_apply,smul_eq_mul,mul_comm]

#print axioms band_probe

end NonLocalLib.Kernel.FractionalObservation

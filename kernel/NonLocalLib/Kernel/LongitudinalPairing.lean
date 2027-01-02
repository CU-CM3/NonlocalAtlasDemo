module

public import NonLocalLib.Kernel.LongitudinalOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Identification of the bond multiplier by its physical weak action

Fubini is justified with the product of the second-moment density and
an L¹ pairing in frequency. No separate integrability of the kernel or
of the unweighted pointwise increments is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Longitudinal

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Module Real FourierTransform NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Kernel.L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e g : E}

def tested (k : ℝ → ℝ) (e g : E) (u v : Data E) (z ξ : E) : ℂ :=
  (summand k e g z ξ : ℂ) * inner ℂ (v ξ) (u ξ)

def bondPair (k : ℝ → ℝ) (e g : E) (u v : Data E) (z : E) : ℂ :=
  (coefficient k e g z : ℂ) * inner ℂ (step z v) (step z u)

theorem tested_int (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) (u v : Data E) :
    Integrable (Function.uncurry (tested k e g u v)) (volume.prod volume) := by
  have hv := (L2.integrable_inner (𝕜 := ℂ) v u).norm
  have hm : Measurable (Function.uncurry (tested k e g u v)) := by
    have hc := Complex.continuous_ofReal.measurable.comp (joint hk.measurable e g)
    have hu := (Lp.stronglyMeasurable u).measurable
    have hv' := (Lp.stronglyMeasurable v).measurable
    have hi : Measurable (fun ξ => inner ℂ (v ξ) (u ξ)) := by
      simp only [RCLike.inner_apply]
      fun_prop
    exact hc.mul (hi.comp measurable_snd)
  apply ((hk.finite.mul_const ((2*π)^2)).mul_prod hv).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [Function.uncurry_apply_pair,tested,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (summand_bound hk he hg _ _) (norm_nonneg _)

private theorem scalar_product (c x y : ℂ) :
    inner ℂ (c * x) (c * y) = ((‖c‖^2 : ℝ) : ℂ) * inner ℂ x y := by
  rw [RCLike.inner_apply,RCLike.inner_apply,map_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem row_eq (k : ℝ → ℝ) (e g : E) (u v : Data E) (z : E) :
    (∫ ξ, tested k e g u v z ξ) = bondPair k e g u v z := by
  rw [bondPair,← Lp.inner_fourier_eq (step z v) (step z u)]
  have ft (w : Data E) : 𝓕 (step z w) = op volume 2 (stepSymbol z) w := by
    change 𝓕 (𝓕⁻ (op volume 2 (stepSymbol z) w)) = _
    rw [fourier_fourierInv_eq]
  rw [ft,ft,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(stepSymbol_bound z).apply_ae v,(stepSymbol_bound z).apply_ae u]
    with ξ hv hu
  rw [hv,hu,scalar_product,tested,summand,Complex.ofReal_mul,mul_assoc]

theorem weak_entry (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) (u v : Data E) :
    Integrable (bondPair k e g u v) ∧
    inner ℂ v (entry k e g u) = ∫ z, bondPair k e g u v z := by
  have hi := tested_int hk he hg u v
  rw [show bondPair k e g u v = fun z => ∫ ξ, tested k e g u v z ξ
    from funext fun z => (row_eq k e g u v z).symm]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,L2.inner_def]
  apply integral_congr_ae
  unfold entry
  filter_upwards [(symbol_bound hk he hg).apply_ae u] with ξ hξ
  rw [hξ]
  unfold tested
  rw [integral_mul_const,integral_complex_ofReal,RCLike.inner_apply,RCLike.inner_apply,
    mul_assoc]
  rfl

end NonLocalLib.Kernel.Longitudinal

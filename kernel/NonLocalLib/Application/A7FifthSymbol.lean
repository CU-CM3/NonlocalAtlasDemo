module

public import NonLocalLib.Application.A7FifthCauchy
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Real symbol of an even jump density

The Fourier character has unit modulus. For an even probability
kernel its real transform lies below one and vanishes at infinity.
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

structure Law (J : X → ℝ) : Prop where
  even : ∀ x, J (-x) = J x
  nonneg : ∀ x, 0 ≤ J x
  unit : (∫ x, J x) = 1

theorem Law.integrable (h : Law J) : Integrable J := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans h.unit)

def loss (J : X → ℝ) (ξ : X) := 1 - (𝓕 (complexify J) ξ).re

theorem Law.transform (h : Law J) (ξ : X) :
    𝓕 (complexify J) ξ = ((1 - loss J ξ : ℝ) : ℂ) := by
  have he : 𝓕⁻ (complexify J) ξ = conj (𝓕 (complexify J) ξ) := by
    rw [Real.fourierInv_eq',Real.fourier_eq',← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul,smul_eq_mul,map_mul,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,Complex.conj_I,complexify,Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  rw [Real.fourierInv_eq_fourier_comp_neg] at he
  have hn : (fun x => complexify J (-x)) = complexify J := by ext; simp [complexify,h.even]
  rw [hn] at he
  have hz := congrArg Complex.im he
  rw [Complex.conj_im] at hz
  apply Complex.ext
  · simp [loss]
  · rw [Complex.ofReal_im]
    linarith

theorem Law.loss_nonneg (h : Law J) (ξ : X) : 0 ≤ loss J ξ := by
  apply sub_nonneg.mpr
  refine (Complex.re_le_norm _).trans ((Real.norm_fourier_le_integral_norm _ _).trans ?_)
  simpa only [complexify,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
    using h.unit.le

theorem Law.continuous (h : Law J) : Continuous (loss J) := by
  have hf : Continuous (𝓕 (complexify J)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (embed_integrable h.integrable)
  exact continuous_const.sub (Complex.continuous_re.comp hf)

theorem infinity (J : X → ℝ) :
    Tendsto (𝓕 (complexify J)) (cocompact X) (𝓝 0) :=
  tendsto_integral_exp_inner_smul_cocompact (complexify J)

#print axioms Law.transform
#print axioms infinity

end NonLocalLib.Application.A7.Fifth

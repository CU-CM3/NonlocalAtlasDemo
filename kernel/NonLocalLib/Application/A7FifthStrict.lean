module

public import NonLocalLib.Application.A7FifthSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A nonzero frequency loses amplitude

If the average phase has real part one, the character fixes the
density almost everywhere. Its Fourier transform would then be
periodic in this direction, contradicting Riemann–Lebesgue.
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

theorem Law.stationary (h : Law J) (hz : loss J ξ = 0) :
    ∀ᵐ x ∂volume, 𝐞 (-⟪x,ξ⟫) • complexify J x = complexify J x := by
  let z (x : X) := 𝐞 (-⟪x,ξ⟫) • complexify J x
  have hi : Integrable z := (Real.fourierIntegral_convergent_iff ξ).mpr
    (embed_integrable h.integrable)
  have hn (x : X) : ‖z x‖ = J x := by
    unfold z
    rw [Circle.norm_smul,complexify,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
  have he : (fun x => (z x).re) =ᵐ[volume] J := by
    apply (integral_eq_iff_of_ae_le hi.re h.integrable
      (ae_of_all _ fun x => (Complex.re_le_norm _).trans_eq (hn x))).mp
    rw [integral_re hi,h.unit]
    exact (sub_eq_zero.mp hz).symm
  filter_upwards [he] with x hx
  change z x = _
  apply Complex.ext
  · exact hx
  rw [complexify,Complex.ofReal_im]
  have hh := Complex.sq_norm_sub_sq_re (z x)
  rw [hn,hx,sub_self] at hh
  exact sq_eq_zero_iff.mp hh.symm

theorem Law.period (h : Law J) (hz : loss J ξ = 0) (η : X) :
    𝓕 (complexify J) (η+ξ) = 𝓕 (complexify J) η := by
  rw [Real.fourier_eq,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [h.stationary hz] with x hx
  rw [inner_add_right,neg_add,AddChar.map_add_eq_mul,mul_smul,hx]

theorem Law.strict (h : Law J) (hx : ξ ≠ 0) : 0 < loss J ξ := by
  by_contra! hn
  have hz := le_antisymm hn (h.loss_nonneg ξ)
  have he (n : ℕ) : 𝓕 (complexify J) (n • ξ) = 1 := by
    induction n with
    | zero =>
      rw [zero_smul,Real.fourier_eq]
      simpa [complexify,← integral_complex_ofReal] using congrArg Complex.ofReal h.unit
    | succ n ih => rw [succ_nsmul,h.period hz,ih]
  have ht : Tendsto (fun n : ℕ => n • ξ) atTop (cocompact X) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp_rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const
      (norm_pos_iff.mpr hx)
  have hj := (infinity J).comp ht
  simp only [Function.comp_def,he] at hj
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hj)

#print axioms Law.strict

end NonLocalLib.Application.A7.Fifth

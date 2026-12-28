module

public import NonLocalLib.Application.A7FifthAsymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# When does the norm coefficient describe the orbit?

A strictly positive inverse value at the origin distinguishes different
coefficients. No differentiability or positivity of the initial datum
is assumed in this characterization.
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

variable [Nontrivial X]

theorem attractor_origin (ha : 0 < a) (hA : 0 < A) :
    attractor a A (0:X) ≠ 0 := by
  let B := coefficientInCycles a A
  have hB : 0 < B := by unfold B coefficientInCycles; positivity
  have hp : 0 < ∫ ξ : X, exp (-(B * ‖ξ‖ ^ a)) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
        (exponential_integrable X ha hB)]
    have hs : Function.support (fun ξ : X => exp (-(B * ‖ξ‖ ^ a))) = univ := by
      exact eq_univ_of_forall (fun _ => (exp_pos _).ne')
    rw [hs]
    exact isOpen_univ.measure_pos volume univ_nonempty
  rw [attractor,Real.fourierInv_eq]
  simpa [multiplier,B,integral_complex_ofReal,-Complex.ofReal_exp] using Complex.ofReal_ne_zero.mpr hp.ne'

-- claim: A7-t1@1
/-- Theorem 1, p. 273. Within its Fourier hypotheses the L¹ norm is
the coefficient of the uniform profile if and only if the real datum
is nonnegative almost everywhere. The equivalence uses uniqueness
of the limit at just one point, the spatial origin. -/
theorem norm_criterion (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (g : angularExpansion J a A) {u : State X} (hu : Integrable (angular (⇑u))) :
    Asymptotic J a A u ‖u‖ ↔ ∀ᵐ x ∂volume, 0 ≤ u x := by
  obtain ⟨_,hs,hp⟩ := signed_profile h ha hA g hu
  refine ⟨fun hm => ?_,hp⟩
  unfold Asymptotic at hs hm
  have he := tendsto_nhds_unique (hs.tendsto_at 0) (hm.tendsto_at 0)
  have em := Complex.ofReal_injective
    (mul_right_cancel₀ (attractor_origin (X:=X) ha hA) he)
  rw [L1.norm_eq_integral_norm] at em
  have hi := L1.integrable_coeFn u
  filter_upwards [(integral_eq_iff_of_ae_le hi hi.norm
    (Eventually.of_forall fun x => Real.le_norm_self _)).mp em] with x hx
  exact hx.symm ▸ (norm_nonneg (u x))

#print axioms norm_criterion

end NonLocalLib.Application.A7.Fifth

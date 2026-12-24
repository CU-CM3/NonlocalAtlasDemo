module

public import NonLocalLib.Application.C2CompletePhysical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · The action on the full Sobolev scale

For Proposition 5.6, PDF pp. 27–29, all admissible source
and target orders give a single action on test functions.
Such an action fixes the continuous extension uniquely. The
order loss is exactly s from the finite (1+s) moment, and
the bound is independent of the source order.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k φ : ℝ → ℝ} {ε t s : ℝ}

/-- The same Schwartz function as an element of each Sobolev space. -/
def test (t : ℝ) (ψ : 𝓢(R n, ℂ)) := (coord n t).symm (testData t ψ)

@[simp] theorem test_dist (ψ : 𝓢(R n, ℂ)) : (test t ψ).dist = (ψ : 𝓢'(R n, ℂ)) := by
  rw [test, from_coord, realize_testData]

theorem test_physical (ψ : 𝓢(R n, ℂ)) : ⇑(physicalInput n (test 1 ψ)) =ᵐ[volume] ψ := by
  change ⇑(physical (coord n 1 ((coord n 1).symm (testData 1 ψ)))) =ᵐ[volume] ψ
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact physical_test ψ

theorem test_frequency (K : SecondMoment n k) (i : Fin n)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := R n) k s))
    (t : ℝ) (ψ : 𝓢(R n, ℂ)) :
    ⇑(orderMap k (frame n i) s (testData t ψ)) =ᵐ[volume]
      fun ξ => ((weight ξ ^ (t-s) : ℝ) : ℂ) *
        (Complex.I * (cycles k (frame n i) ξ : ℂ) * 𝓕 (ψ : R n → ℂ) ξ) := by
  have b := order_multiplier K.measurable K.nonneg ((frame n).orthonormal.1 i) hs hs' hm
  unfold orderMap cost
  filter_upwards [b.apply_ae (testData t ψ), testData_ae t ψ] with ξ he hξ
  rw [he, hξ, RadialDerivative.chart]

theorem test_action (K : SecondMoment n k) (i : Fin n)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := R n) k s))
    (t : ℝ) (ψ : 𝓢(R n, ℂ)) :
    (nonlocalDerivative t s k i (test t ψ)).dist =
      (forward k i (test 1 ψ) : 𝓢'(R n, ℂ)) := by
  rw [forward_dist, nonlocalDerivative, nonlocalDerivative, transport_dist, transport_dist,
    test, test, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  apply (fourierEquiv ℂ 𝓢'(R n, ℂ)).injective
  change 𝓕 (_ : 𝓢'(R n, ℂ)) = 𝓕 (_ : 𝓢'(R n, ℂ))
  rw [realize_fourier, realize_fourier]
  ext f
  rw [smulLeftCLM_apply_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [test_frequency K i hs hs' hm t ψ,
    test_frequency K i zero_le_one le_rfl K.order_one 1 ψ] with ξ he he'
  have hw (q : ℝ) := congrArg Complex.ofReal (undo_weight q ξ)
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hw
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), he, he']
  simp only [smul_eq_mul]
  have e (q : ℝ) (v : ℂ) :
      ((((1+‖ξ‖^2)^(-q/2) : ℝ) : ℂ) * f ξ) * ((weight ξ ^ q : ℝ) * v) = f ξ * v := by
    rw [mul_mul_mul_comm, hw q, one_mul]
  rw [e, e]

theorem dist_injective : Injective (H.dist (n := n) (t := t)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ rfl
  rfl

theorem unique_extension (K : SecondMoment n k) (i : Fin n)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := R n) k s))
    (A : H n t →L[ℂ] H n (t-s))
    (hA : ∀ ψ, (A (test t ψ)).dist = (forward k i (test 1 ψ) : 𝓢'(R n, ℂ))) :
    A = nonlocalDerivative t s k i := by
  apply ContinuousLinearMap.ext
  intro u
  let B := nonlocalDerivative t s k i
  rw [← (coord n t).symm_apply_apply u]
  apply (testData_dense t).induction_on
    (p := fun x => A ((coord n t).symm x) = B ((coord n t).symm x))
  · exact isClosed_eq (A.continuous.comp (coord n t).symm.continuous)
      (B.continuous.comp (coord n t).symm.continuous)
  · intro ψ
    exact dist_injective ((hA ψ).trans (test_action K i hs hs' hm t ψ).symm)

#print axioms test_action
#print axioms unique_extension

end NonLocalLib.Application.C2Complete.Sobolev

module

public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-!
# The L¹ convolution operator and its Fourier observations

Finite-dimensional real inner product spaces carry the canonical volume
measure. Complex-valued functions allow direct Fourier identities. Everything
is defined on equivalence classes, with almost-everywhere statements used at
the interfaces to pointwise integrals.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Convolution

open MeasureTheory Filter ContinuousLinearMap
open scoped FourierTransform _root_.Convolution

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

abbrev Density (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  Lp ℂ 1 (volume : Measure X)

variable {J : X → ℂ}

/-- Young's L¹ estimate, proved by comparison with the convolution of
the absolute values and the integral-of-convolution identity. -/
theorem young (hj : Integrable J) {f : X → ℂ} (hf : Integrable f) :
    (∫ x, ‖(J ⋆[mul ℂ ℂ] f) x‖) ≤ (∫ x, ‖J x‖) * (∫ x, ‖f x‖) := by
  let a := fun x => ‖J x‖
  let b := fun x => ‖f x‖
  calc
    _ ≤ ∫ x, (a ⋆[mul ℝ ℝ] b) x := by
      apply integral_mono (hj.integrable_convolution (mul ℂ ℂ) hf).norm
        (hj.norm.integrable_convolution (mul ℝ ℝ) hf.norm)
      intro x
      change ‖(J ⋆[mul ℂ ℂ] f) x‖ ≤ (a ⋆[mul ℝ ℝ] b) x
      rw [convolution_def, convolution_def]
      simpa only [mul_apply', norm_mul] using
        norm_integral_le_integral_norm (fun t => J t * f (x - t))
    _ = _ := integral_convolution (mul ℝ ℝ) hj.norm hf.norm

def act (hj : Integrable J) (u : Density X) : Density X :=
  (hj.integrable_convolution (mul ℂ ℂ) (L1.integrable_coeFn u)).toL1 _

theorem act_ae (hj : Integrable J) (u : Density X) :
    (⇑(act hj u)) =ᵐ[volume] J ⋆[mul ℂ ℂ] (⇑u) :=
  Integrable.coeFn_toL1 _

theorem bound (hj : Integrable J) (u : Density X) :
    ‖act hj u‖ ≤ (∫ x, ‖J x‖) * ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have eq : (fun x => ‖act hj u x‖) =ᵐ[volume]
      (fun x => ‖(J ⋆[mul ℂ ℂ] (⇑u)) x‖) := (act_ae hj u).mono fun _ h => congrArg norm h
  rw [integral_congr_ae eq]
  exact young hj (L1.integrable_coeFn u)

/-- Linear convolution on the ambient space, including noncompact domains. -/
def operator (hj : Integrable J) : Density X →L[ℂ] Density X :=
  LinearMap.mkContinuous
    { toFun := act hj
      map_add' := by
        intro u v
        apply Lp.ext
        refine (act_ae hj (u + v)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        rw [convolution_congr (mul ℂ ℂ) (EventuallyEq.rfl (f := J)) (Lp.coeFn_add u v)]
        filter_upwards [hj.ae_convolution_exists (mul ℂ ℂ) (L1.integrable_coeFn u),
          hj.ae_convolution_exists (mul ℂ ℂ) (L1.integrable_coeFn v),
          act_ae hj u, act_ae hj v] with x hx hy hu hv
        rw [Pi.add_apply, hu, hv]
        exact hx.distrib_add hy
      map_smul' := by
        intro c u
        change act hj (c • u) = c • act hj u
        apply Lp.ext
        refine (act_ae hj _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
        rw [convolution_congr (mul ℂ ℂ) (EventuallyEq.rfl (f := J)) (Lp.coeFn_smul c u),
          convolution_smul]
        filter_upwards [act_ae hj u] with x hx
        rw [Pi.smul_apply, Pi.smul_apply, hx] }
    (∫ x, ‖J x‖) (bound hj)

/-- Fourier coefficient as a bounded linear map. -/
def observe (ξ : X) : Density X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => 𝓕 (⇑u) ξ
      map_add' := by
        intro u v
        rw [Real.fourier_congr_ae (Lp.coeFn_add u v), Real.fourier_eq, Real.fourier_eq,
          Real.fourier_eq]
        simp only [Pi.add_apply, smul_add]
        exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr (L1.integrable_coeFn u))
          ((Real.fourierIntegral_convergent_iff ξ).mpr (L1.integrable_coeFn v))
      map_smul' := by
        intro c u
        change 𝓕 (⇑(c • u)) ξ = c • 𝓕 (⇑u) ξ
        rw [Real.fourier_congr_ae (Lp.coeFn_smul c u), Real.fourier_eq, Real.fourier_eq,
          ← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => smul_comm _ c (u x) }
    1 (by
      intro u
      rw [one_mul, L1.norm_eq_integral_norm]
      exact Real.norm_fourier_le_integral_norm _ ξ)

theorem observe_apply (ξ : X) (u : Density X) : observe ξ u = 𝓕 (⇑u) ξ := rfl

theorem observe_convolution (hj : Integrable J) (ξ : X) (u : Density X) :
    observe ξ (operator hj u) = 𝓕 J ξ * observe ξ u := by
  change 𝓕 (⇑(act hj u)) ξ = 𝓕 J ξ * 𝓕 (⇑u) ξ
  rw [Real.fourier_congr_ae (act_ae hj u)]
  exact Real.fourier_mul_convolution_eq hj (L1.integrable_coeFn u) ξ

/-- Real time, complex scalar frequency. Use an integrating factor so
zeros of the initial coefficient require no special branch. -/
theorem modal (z : ℝ → ℂ) (a : ℂ)
    (diff : ∀ t, HasDerivAt z (a * z t) t) (t : ℝ) :
    z t = Complex.exp (a * t) * z 0 := by
  let w := fun s : ℝ => Complex.exp (-(a * s)) * z s
  have dw (s : ℝ) : HasDerivAt w 0 s := by
    have hd : HasDerivAt (fun r : ℝ => -(a * r)) (-a) s := by
      have h := ((hasDerivAt_id' s).ofReal_comp.const_mul a).neg
      rw [Complex.ofReal_one, mul_one] at h
      exact h
    have h := hd.cexp.mul (diff s)
    convert h using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (dw s).differentiableAt)
    (fun s => (dw s).deriv) t 0
  change Complex.exp (-(a * t)) * z t = Complex.exp (-(a * (↑(0 : ℝ) : ℂ))) * z 0 at h
  rw [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    Complex.exp_neg] at h
  rw [← h, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end NonLocalLib.Kernel.Convolution

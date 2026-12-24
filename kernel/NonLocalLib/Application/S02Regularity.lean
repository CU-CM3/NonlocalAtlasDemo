module

public import NonLocalLib.Kernel.PowerInverse
public import NonLocalLib.Kernel.CubicSeries
public import NonLocalLib.Kernel.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S02 · Regularity for singular kernels

Du and Yang (2016), Lemma 3, pp. 1905–1906 and §4.4, p. 1914.
The multiplier is the eigenvalue of the negative operator. The
positive and negative frequencies of the periodic solution are
included, while the mean mode is free.
-/

public section
namespace NonLocalLib.Application.S02Regularity
open MeasureTheory Real NonLocalLib.Kernel FourierWeight PowerProfile
open scoped ContDiff

attribute [local instance] NonLocalLib.Kernel.FourierWeight.period
variable {α δ s : ℝ}

-- claim: S02-lemma-3@1
/-- Full weighted-coefficient implication of Lemma 3 at fixed horizon,
including α = 1. The symbol is the actual power-profile integral.
Control of all frequencies follows from a short-interval lower bound
and the inverse-gap estimate. The Fourier equations are assumed.
The weight equals |n| off zero and 1 at zero. -/
theorem gainRegularity (ha : 0 < α) (ha' : α < 3) (hd : 0 < δ)
    (a f : ℤ → ℂ) (hf : Sobolev s f) (eq : Modes α δ a f) :
    Sobolev (s + max 0 (α-1)) a :=
  regularity ha ha' hd hf eq

#print axioms gainRegularity

-- claim: S02-case-III-IV@1
/-- From the Fourier equations of a bounded steady state, construct
an a.e. equal continuous representative for α > 3/2. Prove smoothness
of its lift to the real line when α ≥ 2. The proof expands the cubic
by absolutely convergent convolution and bootstraps all polynomial
moments. The weak-to-Fourier passage and boundedness are inputs. -/
theorem steady (ha : 3/2 < α) (ha' : α < 3) (hd : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (u : Space) {B : ℝ}
    (bound : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖u x‖ ≤ B)
    (balance : ∀ n : ℤ, n ≠ 0 → (ε:ℂ)^2 *
      ((Symbol.eigen (density α) δ n : ℂ) * AddCircle.fourierCoeff u n) =
        AddCircle.fourierCoeff (fun x => u x - (u x)^3) n) :
    ∃ v : FourierWeight.Circle → ℂ, Continuous v ∧
      v =ᵐ[AddCircle.haarAddCircle] (u : FourierWeight.Circle → ℂ) ∧
      (2 ≤ α → ContDiff ℝ ∞ (fun x : ℝ => v (x : FourierWeight.Circle))) := by
  have eq : Modes α δ (AddCircle.fourierCoeff u)
      (AddCircle.fourierCoeff (reaction ((ε:ℂ)^2)⁻¹ u)) := by
    intro n hn
    have he : (ε:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε.ne')
    have h := AddCircle.fourierCoeff_const_smul
      (fun x => u x - (u x)^3) ((ε:ℂ)^2)⁻¹ n
    rw [smul_eq_mul,← balance n hn,inv_mul_cancel_left₀ he] at h
    exact h.symm
  have h0 := absolute_of_half ha ha' hd (bounded_force _ u bound) eq
  refine ⟨series (AddCircle.fourierCoeff u),series_continuous h0.norm,
    reconstruct u h0.norm,?_⟩
  intro h2
  rw [reaction_coeff _ u h0] at eq
  exact smooth (polynomial_iteration (G := polynomial ((ε:ℂ)^2)⁻¹) h0
    (fun _ hk => polynomial_abs _ hk) ⟨_,fullDerivative h2 ha' hd eq⟩)

#print axioms steady

end NonLocalLib.Application.S02Regularity

module

public import NonLocalLib.Application.C9SchwartzSymbol
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

theorem complex_tests [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) (v : R)
    {ψ : R → ℂ} (h : ContDiff ℝ ∞ ψ) (c : HasCompactSupport ψ) :
    Integrable (fun x => cPotential s f x * fderiv ℝ ψ x v) ∧
    Integrable (fun x => derivativeField s f v x * ψ x) ∧
    (∫ x, derivativeField s f v x * ψ x) =
      -(∫ x, cPotential s f x * fderiv ℝ ψ x v) := by
  let a := Complex.reCLM ∘ ψ
  let b := Complex.imCLM ∘ ψ
  have da : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp h
  have db : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp h
  have sa : HasCompactSupport a := c.comp_left (g:=Complex.reCLM) (map_zero _)
  have sb : HasCompactSupport b := c.comp_left (g:=Complex.imCLM) (map_zero _)
  obtain ⟨ai,aj,atst⟩ := real_tests hs lt f v da sa
  obtain ⟨bi,bj,btst⟩ := real_tests hs lt f v db sb
  have eqD (x) : cPotential s f x * fderiv ℝ ψ x v =
      cPotential s f x * (fderiv ℝ a x v : ℂ) +
      Complex.I * (cPotential s f x * (fderiv ℝ b x v : ℂ)) := by
    have hd := (h.differentiable (by simp) x).hasFDerivAt
    have r : fderiv ℝ a x v = (fderiv ℝ ψ x v).re := by
      rw [show fderiv ℝ a x = _ from (Complex.reCLM.hasFDerivAt.comp x hd).fderiv]
      rfl
    have i : fderiv ℝ b x v = (fderiv ℝ ψ x v).im := by
      rw [show fderiv ℝ b x = _ from (Complex.imCLM.hasFDerivAt.comp x hd).fderiv]
      rfl
    rw [r,i,mul_left_comm Complex.I,mul_comm Complex.I,← mul_add,Complex.re_add_im]
  have eqG (x) : derivativeField s f v x * ψ x =
      derivativeField s f v x * (a x : ℂ) + Complex.I * (derivativeField s f v x * (b x : ℂ)) := by
    rw [mul_left_comm Complex.I,mul_comm Complex.I,← mul_add]
    exact congrArg _ (Complex.re_add_im (ψ x)).symm
  simp_rw [eqD,eqG]
  refine ⟨ai.add (bi.const_mul _),aj.add (bj.const_mul _),?_⟩
  rw [integral_add aj (bj.const_mul _), integral_add ai (bi.const_mul _), integral_const_mul,
    integral_const_mul,atst,btst,mul_neg,neg_add]

def axis (j : Fin n) : R := EuclideanSpace.basisFun (Fin n) ℝ j

def positiveSymbol (s : ℝ) (ξ : R) (j : Fin n) : ℂ :=
  ((2 * Real.pi : ℝ) ^ s : ℝ) * Complex.I * (ξ j : ℂ) *
    (‖ξ‖ ^ (s - 1) : ℝ)

theorem axis_symbol [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ))
    (ξ : R) (j : Fin n) :
    𝓕 (derivativeField s f (axis j)) ξ = positiveSymbol s ξ j * 𝓕 (⇑f) ξ := by
  rw [complex_symbol hs lt,real_inner_comm,axis,EuclideanSpace.basisFun_inner]
  simp only [positiveSymbol,dual,Complex.ofReal_mul]
  ring

-- claim: C9-t1-4@2
/-- Shieh and Spector, Theorem 1.4 with the corrected sign in (7).
For the negative exponential in footnote 1 the derivative in (6) has
a positive i multiplier. The input is any complex Schwartz function.
We identify its weak derivative on every compact smooth test, using
the normalized potential, and compute the ordinary Fourier transform
of its integrable representative at every frequency including zero.
The negative sign printed on p. 6 is not the asserted identity. -/
theorem fourierDerivative [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) (j : Fin n) :
    let D := derivativeField s f (axis j)
    (∀ᵐ x ∂volume, Integrable
      (fun y => (riesz n s (gammaRiesz n (1-s)) (x-y) : ℂ) * f y)) ∧
    Integrable D ∧
    (∀ ψ : R → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => cPotential s f x * fderiv ℝ ψ x (axis j)) ∧
      Integrable (fun x => D x * ψ x) ∧
      (∫ x, D x * ψ x) = -(∫ x, cPotential s f x * fderiv ℝ ψ x (axis j))) ∧
    ∀ ξ : R, 𝓕 D ξ =
      ((2 * Real.pi : ℝ) ^ s : ℝ) * Complex.I * (ξ j : ℂ) *
        (‖ξ‖ ^ (s - 1) : ℝ) * 𝓕 (⇑f) ξ :=
  ⟨(cPotential_ae hs lt f).mono (fun _ h => h.1),complex_mem hs lt f _,
    fun _ => complex_tests hs lt f _,fun ξ => axis_symbol hs lt f ξ j⟩

#print axioms fourierDerivative

end NonLocalLib.Application.C9

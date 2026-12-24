module

public import NonLocalLib.Kernel.Convolution
public import NonLocalLib.Kernel.Semigroup
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A7 · Linear convolution flow

Mathematical model linked to the indexed result. The author's manuscript
and the journal version have different pagination. The Fourier transform
here has Mathlib's convention (including the factor 2π).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7
open MeasureTheory Set NonLocalLib.Kernel.Convolution NonLocalLib.Kernel.Semigroup
open scoped FourierTransform

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℂ}

def generator (hj : Integrable J) : Density X →L[ℝ] Density X :=
  (operator hj - ContinuousLinearMap.id ℂ _).restrictScalars ℝ

theorem coefficient (hj : Integrable J) (ξ : X) (x : Density X) (t : ℝ) :
    observe ξ (evolve (generator hj) x t) =
      Complex.exp ((𝓕 J ξ - 1) * t) * observe ξ x := by
  let z := fun s => observe ξ (evolve (generator hj) x s)
  have line (s : ℝ) : HasDerivAt z ((𝓕 J ξ - 1) * z s) s := by
    have hd := ((observe ξ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (derivative (generator hj) x s)
    let u := evolve (generator hj) x s
    change HasDerivAt z (observe ξ (operator hj u - u)) s at hd
    rw [map_sub, observe_convolution, ← sub_one_mul] at hd
    exact hd
  have h := modal z _ line t
  simpa only [z, initial] using h

-- claim: A7-t2-1@1
/-- Cauchy problem model. For any integrable complex kernel and L¹ datum on
a finite-dimensional real inner product space, construct a continuous
solution of the integral equation for J ∗ u − u, prove uniqueness on the
closed half-line, and compute every Fourier coefficient. The matching
journal version has not been checked here. -/
theorem cauchy (hj : Integrable J) (x : Density X) :
    ∃ u, Mild (generator hj) x u ∧
      (∀ v, Mild (generator hj) x v → EqOn v u (Ici 0)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ ξ : X,
        𝓕 (⇑(u t)) ξ = Complex.exp ((𝓕 J ξ - 1) * t) * 𝓕 (⇑x) ξ :=
  ⟨_, evolves (generator hj) x, fun _ hv => hv.unique, fun t _ ξ => coefficient hj ξ x t⟩

#print axioms cauchy

end NonLocalLib.Application.A7

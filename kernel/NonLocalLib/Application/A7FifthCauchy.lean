module

public import NonLocalLib.Application.A7FifthReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Whole-space evolution with real data

Chasseigne, Chaves and Rossi, Theorem 2.1, p. 278. Formula (1) holds
for the actual spatial convolution. The character in the final display
is written in angular frequency by evaluating the Fourier transform
at ξ/(2π). The integrated equation yields uniqueness on [0,∞).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}

open NonLocalLib.Kernel.Convolution
open scoped FourierTransform

def angular (f : X → ℝ) (ξ : X) :=
  𝓕 (complexify f) ((2 * Real.pi)⁻¹ • ξ)

theorem coefficient_real (hj : Integrable J) (u : State X) {t : ℝ} (ht : 0 ≤ t) (ξ : X) :
    𝓕 (complexify (⇑(evolve (rate hj) u t))) ξ =
      Complex.exp ((𝓕 (complexify J) ξ - 1) * t) * 𝓕 (complexify (⇑u)) ξ := by
  let j := embed_integrable hj
  have he : insert (evolve (rate hj) u t) = evolve (generator j) (insert u) t :=
    intertwine (rate hj) (generator j) insert (lift_rate hj) u (show t ∈ Ici 0 from ht)
  have hi (w : State X) : observe ξ (insert w) = 𝓕 (complexify (⇑w)) ξ :=
    Real.fourier_congr_ae (show ⇑(insert w) =ᵐ[volume] complexify (⇑w)
      from insert_ae w) ξ
  rw [← hi,← hi,he,coefficient j]

-- claim: A7-t2-1@1
/-- Theorem 2.1, p. 278 and (1), p. 272. Every integrable real kernel
and L¹ datum have a unique continuous integral orbit for nonnegative
times, with the stated Fourier formula and a strong time derivative.
Integrability of the initial transform is unnecessary for these claims. -/
theorem cauchy_problem (hj : Integrable J) (u : State X) :
    (∀ f, ∀ᵐ x ∂volume, rate hj f x = (∫ y, J (x-y) * f y) - f x) ∧
    ∃ v, Mild (rate hj) u v ∧ (∀ w, Mild (rate hj) u w → EqOn w v (Ici 0)) ∧
      (∀ t, HasDerivAt v (rate hj (v t)) t) ∧
      ∀ t, 0 ≤ t → ∀ ξ, angular (⇑(v t)) ξ =
        Complex.exp ((angular J ξ - 1) * t) * angular (⇑u) ξ :=
  ⟨rate_ae hj,_,evolves (rate hj) u,fun _ hw => hw.unique,
    derivative (rate hj) u,fun _ ht ξ => coefficient_real hj u ht ((2 * Real.pi)⁻¹ • ξ)⟩

#print axioms cauchy_problem

end NonLocalLib.Application.A7.Fifth

module

public import NonLocalLib.Application.C9DirichletRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.13 for the convolution space and the distributional Riesz gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem integrands (Ω : Set (Space n)) (A : Lp (X →L[ℝ] X) ∞ (volume : Measure X))
    (g : Lp ℝ 2 (volume.restrict Ω)) (v : Field n) (U V : VectorField n) :
    Integrable (fun x => ⟪A x (U x),V x⟫) ∧ IntegrableOn (fun x => g x*v x) Ω := by
  constructor
  · apply (L2.integrable_inner (𝕜:=ℝ) (WeakForm.multiply A U) V).congr
    filter_upwards [WeakForm.multiply_coe A U] with x hx
    rw [hx]
  exact (Lp.memLp g).integrable_mul ((Lp.memLp v).mono_measure Measure.restrict_le_self)

-- claim: C9-t1-13@1
/-- Shieh–Spector, Theorem 1.13 and Remark 1.14. The affine class
and its homogeneous test space use the actual convolution of Definition 2.1.
Both derivatives are identified by (6). The coefficient acts on all of
Euclidean space and need not be symmetric. -/
theorem dirichlet [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (A : Lp (X →L[ℝ] X) ∞ (volume : Measure X)) (g : Lp ℝ 2 (volume.restrict Ω))
    (φ : Field n) (hf : BesselRange s φ 2) (hp : Admits s φ)
    (ha : 0 < a) (hell : ∀ᵐ x ∂volume, ∀ z, a * ‖z‖^2 ≤ ⟪A x z,z⟫) :
    (∀ v : Field n, BesselRange s v 2 → (v : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 →
      Admits s v ∧ ∃! V : VectorField n, Physical s v V) ∧
    ∃! u : Field n, BesselRange s u 2 ∧
      (u : X → ℝ) =ᵐ[volume.restrict Ωᶜ] (φ : X → ℝ) ∧
      Admits s u ∧ ∃ U : VectorField n, Physical s u U ∧
        ∀ (v : Field n) (V : VectorField n), BesselRange s v 2 →
          (v : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 → Physical s v V →
          (∫ x, ⟪A x (U x),V x⟫) = ∫ x in Ω, g x * v x := by
  simp only [range_iff hs] at hf ⊢
  exact ⟨admissible_tests hs hl ho hb,weak hs hl ho hb A g φ hf hp ha hell⟩

#print axioms dirichlet
#print axioms integrands

end NonLocalLib.Application.C9.Dirichlet

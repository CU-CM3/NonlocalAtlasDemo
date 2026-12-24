module

public import NonLocalLib.Kernel.WeakForm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# C9 · An affine problem for a fractional gradient

Shieh and Spector, arXiv:1403.7942v2 (2016), Theorem 1.13.
The representation maps J and D are explicit inputs. The construction
does not redefine a fractional gradient or identify a Sobolev space.
-/

@[expose] public section

open NonLocalLib.Kernel MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NonLocalLib.Application.C9

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

-- claim: C9-t1-13@1
/-- Theorem 1.13, (8), p. 8 and the reduction in (11), pp. 20–21. For a
Hilbert space represented by a field J and a gradient D, prove existence
and uniqueness with prescribed exterior values. The matrix coefficient
is in L∞ and elliptic almost everywhere. The operator maps J and D and
the Poincaré estimate for D on zero-exterior fields are inputs. Their
construction for the paper's fractional Sobolev space remains separate. -/
theorem ellipticDirichlet {n : ℕ} (Ω : Set (Space n))
    (J : U →L[ℝ] Lp ℝ 2 (volume : Measure (Space n)))
    (D : U →L[ℝ] Lp (Space n) 2 (volume : Measure (Space n)))
    (A : Lp (Space n →L[ℝ] Space n) ∞ (volume : Measure (Space n)))
    (g : Lp ℝ 2 (volume.restrict Ω)) (φ : U) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hell : ∀ᵐ x ∂volume, ∀ z, a * ‖z‖ ^ 2 ≤ ⟪A x z, z⟫)
    (hgrad : ∀ v, (J v : Space n → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 →
      c * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2) :
    ∃! u, (J u : Space n → ℝ) =ᵐ[volume.restrict Ωᶜ] (J φ : Space n → ℝ) ∧
      ∀ v, (J v : Space n → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 →
        (∫ x, ⟪A x (D u x), D v x⟫) = ∫ x in Ω, g x * J v x :=
  WeakForm.exterior_solution Ω Ωᶜ J D A g φ ha hc hell hgrad

#print axioms ellipticDirichlet

end NonLocalLib.Application.C9

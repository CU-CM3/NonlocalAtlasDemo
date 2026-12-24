module

public import NonLocalLib.Kernel.DiracKernel
import Mathlib.Tactic.Ring

/-!
# C2, distributional identifications on smooth test functions

The orientation throughout is the one used in the computation following
(5.2), with differentiation in the integration variable.
-/

public section

open NonLocalLib.Kernel.DiracKernel
open scoped LineDeriv Laplacian RealInnerProductSpace

namespace NonLocalLib.Application.C2

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]

-- claim: C2-P5.1@1
/-- Proposition 5.1, (5.1)–(5.2), pp. 19–20. The distribution with
components minus the directional derivatives of the Dirac mass acts
on the symmetric slices of a compactly supported smooth two-point
field. The result equals divergence on the diagonal in an arbitrary
orthonormal basis. This concerns test functions and makes no assertion
about a family of ordinary kernels. -/
theorem diracDivergence (b : OrthonormalBasis ι ℝ E) (ν : ι → Test (E × E)) (x : E) :
    (∑ i, kernel x (b i) (symmetricSlice (ν i) x)) =
      ∑ i, fderiv ℝ (fun y => ν i (y, y)) x (b i) :=
  Finset.sum_congr rfl fun i _ => diagonal_kernel (ν i) x (b i)

#print axioms diracDivergence

-- claim: C2-P5.2@1
/-- Proposition 5.2, p. 20. Pairing the reversed scalar increment
with each component of the singular kernel gives the negative
gradient in every direction. For a noncompact constant tail we use
the local derivative action and prove equality with testing the
actual distribution on the original whole-space test function.
No pointwise Sobolev identity is inferred. -/
theorem diracAdjoint [FiniteDimensional ℝ E] (u : Test E) (x v : E) :
    action x v (fun y => u x - u y) = -kernel x v u ∧
    -kernel x v u = ⟪-gradient (⇑u) x, v⟫ := by
  refine ⟨reversed x v u, ?_⟩
  rw [inner_neg_left, inner_gradient_left, kernel_apply, action]

#print axioms diracAdjoint

-- claim: C2-P5.4@1
/-- Proposition 5.4, pp. 21–22. Prescribe half the Laplacian of
the Dirac mass as a separate distribution. Its centered action
with prefactor minus two recovers the negative Laplacian on smooth
compactly supported tests. No product of singular distributions
or convergence of regular kernels is required or established. -/
theorem diracComposite [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)
    (u : Test E) (x : E) :
    (2 : ℝ)⁻¹ * Δ (fun y => u y - u x) x = halfLaplacian b x u ∧
    -2 * halfLaplacian b x u = -Δ (⇑u) x := by
  refine ⟨halfLaplacian_centered b x u, ?_⟩
  rw [halfLaplacian_apply]
  ring

#print axioms diracComposite

-- claim: C2-C5.3@1
/-- Corollary 5.3, p. 25. In any coordinate direction, the centered
and reversed tests give the derivative and its negative. Pairing
against an arbitrary distribution also verifies the weak sign
convention. This is a singular prescription outside the ordinary
positive radial kernel class. -/
theorem diracComponents (T : NonLocalLib.Kernel.DiracKernel.Dist E) (φ : Test E) (v : E) :
    (∀ x, action x v (fun y => φ y - φ x) = (∂_{v} φ) x ∧
      action x v (fun y => φ x - φ y) = -(∂_{v} φ) x) ∧
    (∂_{v} T) φ = -T (∂_{v} φ) := by
  obtain ⟨hw, ht⟩ := weak_action T φ v
  refine ⟨fun x => ?_, hw⟩
  rw [centered, reversed, ht]
  exact ⟨rfl, rfl⟩

#print axioms diracComponents

end NonLocalLib.Application.C2

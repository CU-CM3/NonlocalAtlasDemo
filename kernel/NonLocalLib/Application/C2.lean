module

public import NonLocalLib.Kernel.Calculus

/-!
# C2 · The 7 September 2011 preprint

A measure μ replaces Lebesgue measure on the ambient space. Use μ.restrict Ω
for the interior. Both sides of the volume identities integrate first endpoints
in Ω. See Docs/Calculus.md for the source, hypotheses and limits of each result.
-/

@[expose] public section

open MeasureTheory Function
open NonLocalLib.Kernel NonLocalLib.Kernel.Interaction NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.C2

variable {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Operators

variable {α β : X → X → E} {γ : X → X → Vec3}
    (ha : ∀ x y, α y x = -α x y) (hb : ∀ x y, β y x = -β x y)
    (hc : ∀ x y, γ y x = -γ x y)

-- claim: C2-T3.1@1
/-- The three adjoint pairings (3.3)–(3.4), pp. 7–8. Each right hand side
spells out the adjoint, including the opposite order of subtraction in curl.
The three integrable products in PairIntegrable suffice for Fubini. A complete
real target and an s-finite measure are assumed. The maximal operator
domains and identification of Hilbert-space adjoints on them remain open here. -/
theorem adjointPairing [MeasurableSpace X] [CompleteSpace E] (μ : Measure X) [SFinite μ]
    (u : X → ℝ) (v : X → E) (w : X → Vec3)
    (f : X → X → E) (g : X → X → ℝ) (p : X → X → Vec3)
    (hd : (divergence α ha).PairIntegrable μ μ u f)
    (hg : (gradient β hb).PairIntegrable μ μ v g)
    (hr : (curl γ hc).PairIntegrable μ μ w p) :
    (∫ x, ⟪u x, (divergence α ha).point μ f x⟫ ∂μ) =
      (∫ z : X × X, ⟪(u z.1 - u z.2) • α z.1 z.2, f z.1 z.2⟫ ∂μ.prod μ) ∧
    (∫ x, ⟪v x, (gradient β hb).point μ g x⟫ ∂μ) =
      (∫ z : X × X, ⟪⟪v z.1 - v z.2, β z.1 z.2⟫, g z.1 z.2⟫ ∂μ.prod μ) ∧
    (∫ x, ⟪w x, (curl γ hc).point μ p x⟫ ∂μ) =
      ∫ z : X × X, ⟪crossLeft (γ z.1 z.2) (w z.2 - w z.1), p z.1 z.2⟫ ∂μ.prod μ := by
  refine ⟨pairing hd, ?_, ?_⟩
  · simpa only [dual_gradient] using pairing hg
  · simpa only [dual_curl] using pairing hr

#print axioms adjointPairing

-- claim: C2-P3.2@1
/-- Proposition 3.2, p. 10. All three point-to-edge adjoints annihilate
constant fields pointwise. The proof is algebraic. It does not require
constants to be square-integrable or assert the same for point operators. -/
theorem adjointsOfConstants (b : ℝ) (c : E) (d : Vec3) :
    (divergence α ha).dual (fun _ => b) = 0 ∧ (gradient β hb).dual (fun _ => c) = 0 ∧
      (curl γ hc).dual (fun _ => d) = 0 :=
  ⟨dual_const _ _, dual_const _ _, dual_const _ _⟩

#print axioms adjointsOfConstants

-- claim: C2-T4.1@1
/-- The three flux identities (4.3), pp. 13–14. The common region Γ may be
the exact interaction domain from Definition 4.1 or a measurable exterior
cover. The proof requires measurable regions, an s-finite ambient measure
and integrable interior-to-ambient fluxes. These analytic assumptions must
still be verified for any given kernel and field. -/
theorem volumeFlux [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {Ω Γ : Set X} (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (sa : Covers Ω Γ α) (sb : Covers Ω Γ β) (sc : Covers Ω Γ γ)
    (f : X → X → E) (g : X → X → ℝ) (p : X → X → Vec3)
    (hd : Integrable (uncurry ((divergence α ha).edge f)) ((μ.restrict Ω).prod μ))
    (hg : Integrable (uncurry ((gradient β hb).edge g)) ((μ.restrict Ω).prod μ))
    (hr : Integrable (uncurry ((curl γ hc).edge p)) ((μ.restrict Ω).prod μ)) :
    (∫ x in Ω, (divergence α ha).point μ f x ∂μ) =
      (∫ x in Ω, (divergence α ha).point (μ.restrict Γ) f x ∂μ) ∧
    (∫ x in Ω, (gradient β hb).point μ g x ∂μ) =
      (∫ x in Ω, (gradient β hb).point (μ.restrict Γ) g x ∂μ) ∧
    (∫ x in Ω, (curl γ hc).point μ p x ∂μ) =
      ∫ x in Ω, (curl γ hc).point (μ.restrict Γ) p x ∂μ :=
  ⟨EdgeKernel.gauss (covers_divergence ha sa) hΩ hΓ hd,
    EdgeKernel.gauss (covers_gradient hb sb) hΩ hΓ hg,
    EdgeKernel.gauss (covers_curl hc sc) hΩ hΓ hr⟩

#print axioms volumeFlux

end Operators

section Green

variable [MeasurableSpace X] [CompleteSpace F] {μ : Measure X} [SFinite μ]
    {K : EdgeKernel X E F} {Ω Γ : Set X} {u v : X → F} {A : X → X → E →ₗ[ℝ] E}

-- claim: C2-C4.1@1
/-- Integration by parts (4.5), pp. 14–16. Instantiate K with divergence,
gradient or curl. The proof assumes measurable regions, support in an
exterior cover and three integrable products on the interior times the
ambient space. It does not derive those bounds from Sobolev regularity. -/
theorem parts (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    {f : X → X → E} (h : K.PairIntegrable (μ.restrict Ω) μ u f) :
    (∫ x in Ω, ⟪u x, K.point μ f x⟫ ∂μ) -
      (∫ x in Ω, ∫ y in Ω, ⟪K.dual u x y, f x y⟫ ∂μ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) f x⟫ ∂μ :=
  integration_by_parts hs hΩ hΓ h

#print axioms parts

-- claim: C2-C4.2@1
/-- First identities (4.8), pp. 16–17, with the coefficient acting on the
dual of the trial field v and u always the test field. This uses the
consistent test and trial roles of the indexed statement. Support and
integrability of the resulting products are assumed. No existence or
regularity theorem for the resulting equation is claimed. -/
theorem firstGreen (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (h : K.PairIntegrable (μ.restrict Ω) μ u (K.coflux A v)) :
    (∫ x in Ω, ⟪u x, K.point μ (K.coflux A v) x⟫ ∂μ) -
      (∫ x in Ω, ∫ y in Ω, ⟪K.dual u x y, A x y (K.dual v x y)⟫ ∂μ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) (K.coflux A v) x⟫ ∂μ :=
  green_first hs hΩ hΓ h

#print axioms firstGreen

-- claim: C2-C4.3@1
/-- Reciprocal identities (4.9), p. 17, with the same two fields in all terms.
Symmetry refers to the coefficient's two vector slots at each fixed pair.
The proof uses the indexed two-field interpretation and assumes measured
support and product integrability for both orderings of the fields. It
does not establish those assumptions for arbitrary coefficients. -/
theorem secondGreen (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (hA : ∀ x y, (A x y).IsSymmetric)
    (hu : K.PairIntegrable (μ.restrict Ω) μ u (K.coflux A v))
    (hv : K.PairIntegrable (μ.restrict Ω) μ v (K.coflux A u)) :
    (∫ x in Ω, ⟪u x, K.point μ (K.coflux A v) x⟫ -
        ⟪v x, K.point μ (K.coflux A u) x⟫ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) (K.coflux A v) x⟫ -
        ⟪v x, K.point (μ.restrict Γ) (K.coflux A u) x⟫ ∂μ :=
  green_second hs hΩ hΓ hA hu hv

#print axioms secondGreen

end Green

end NonLocalLib.Application.C2

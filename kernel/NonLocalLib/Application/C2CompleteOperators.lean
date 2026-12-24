module

public import NonLocalLib.Application.C2CompleteExchange
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# C2 · Adjoint and flux identities in Euclidean space

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, PDF pp. 8–10, 14–16. The ambient measure is
Lebesgue measure. Each operator accepts its own skew kernel.
The shared interaction domain is precisely (4.1).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete
open MeasureTheory Function NonLocalLib.Kernel NonLocalLib.Kernel.Interaction NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n k : ℕ}

/-- The three kernels and their antisymmetry from Definition 3.1.
The argument dimension n and the field dimension k are independent. -/
structure Operators (n k : ℕ) where
  α : R n → R n → R k
  β : R n → R n → R k
  γ : R n → R n → Vec3
  skewα : ∀ x y, α y x = -α x y
  skewβ : ∀ x y, β y x = -β x y
  skewγ : ∀ x y, γ y x = -γ x y

namespace Operators
variable (P : Operators n k)

abbrev D := divergence P.α P.skewα
abbrev G := gradient P.β P.skewβ
abbrev C := curl P.γ P.skewγ

/-- Definition (4.1) with no choice of a larger exterior cover. -/
def exterior (Ω : Set (R n)) := collar Ω P.α

theorem exterior_iff {Ω : Set (R n)} {y : R n} :
    y ∈ P.exterior Ω ↔ y ∉ Ω ∧ ∃ x ∈ Ω, P.α x y ≠ 0 := Iff.rfl

/-- Equation (3.1a) for the ambient measure, (4.2a) for the
measure restricted to the interaction domain. -/
theorem D_apply (μ : Measure (R n)) (ν : R n → R n → R k) (x : R n) :
    P.D.point μ ν x = ∫ y, ⟪ν x y + ν y x, P.α x y⟫ ∂μ := by
  change (∫ y, ⟪P.α x y, ν x y + ν y x⟫ ∂μ) = _
  simp_rw [real_inner_comm (P.α x _)]

theorem G_apply (μ : Measure (R n)) (η : R n → R n → ℝ) (x : R n) :
    P.G.point μ η x = ∫ y, (η x y + η y x) • P.β x y ∂μ := rfl

theorem C_apply (μ : Measure (R n)) (ξ : R n → R n → Vec3) (x : R n) :
    P.C.point μ ξ x = ∫ y, crossLeft (P.γ x y) (ξ x y + ξ y x) ∂μ := rfl

/-- The right sides of (3.4a)–(3.4c), at every ordered pair. -/
theorem adjoints (u : R n → ℝ) (v : R n → R k) (w : R n → Vec3) (x y : R n) :
    P.D.dual u x y = (u x - u y) • P.α x y ∧
    P.G.dual v x y = ⟪v x - v y, P.β x y⟫ ∧
    P.C.dual w x y = crossLeft (P.γ x y) (w y - w x) :=
  ⟨dual_divergence _ _ _ _ _, dual_gradient _ _ _ _ _, dual_curl _ _ _ _ _⟩

end Operators

/-- The shared interaction domain assumption preceding Definition
4.1. No shape, horizon, or regular boundary assumptions are made. -/
structure Domain (P : Operators n k) (Ω : Set (R n)) : Prop where
  isOpen : IsOpen Ω
  gradient : collar Ω P.β = P.exterior Ω
  curl : collar Ω P.γ = P.exterior Ω

variable {P : Operators n k} {Ω : Set (R n)}

theorem Domain.divergence (_H : Domain P Ω) : Covers Ω (P.exterior Ω) P.D.act :=
  covers_divergence P.skewα (covers_collar Ω P.α)

theorem Domain.grad (H : Domain P Ω) : Covers Ω (P.exterior Ω) P.G.act :=
  covers_gradient P.skewβ (H.gradient ▸ covers_collar Ω P.β)

theorem Domain.rot (H : Domain P Ω) : Covers Ω (P.exterior Ω) P.C.act :=
  covers_curl P.skewγ (H.curl ▸ covers_collar Ω P.γ)

-- claim: C2-T3.1@1
/-- Theorem 3.1, PDF pp. 9–10. These are all three whole-space
adjoints in the pairing sense of Definition 3.2. Pointwise
formulas hold everywhere and the three tests are arbitrary subject
to the stated integrability needed for exchanging the variables. -/
theorem adjoint_identities (P : Operators n k)
    (u : R n → ℝ) (v : R n → R k) (w : R n → Vec3)
    (ν : R n → R n → R k) (η : R n → R n → ℝ) (ξ : R n → R n → Vec3)
    (hd : Pair volume P.D u ν) (hg : Pair volume P.G v η) (hc : Pair volume P.C w ξ) :
    (∀ x y, P.D.dual u x y = (u x - u y) • P.α x y ∧
      P.G.dual v x y = ⟪v x - v y, P.β x y⟫ ∧
      P.C.dual w x y = crossLeft (P.γ x y) (w y - w x)) ∧
    (∫ x, u x * P.D.point volume ν x) =
      (∫ x, ∫ y, ⟪(u x - u y) • P.α x y, ν x y⟫) ∧
    (∫ x, ⟪v x, P.G.point volume η x⟫) =
      (∫ x, ∫ y, ⟪v x - v y, P.β x y⟫ * η x y) ∧
    (∫ x, ⟪w x, P.C.point volume ξ x⟫) =
      (∫ x, ∫ y, ⟪crossLeft (P.γ x y) (w y - w x), ξ x y⟫) := by
  refine ⟨P.adjoints u v w, ?_, ?_, ?_⟩
  · have e := hd.pairing
    rw [integral_prod _ hd.dual] at e
    simpa only [Operators.D, dual_divergence, Real.inner_apply, mul_comm] using e
  · have e := hg.pairing
    rw [integral_prod _ hg.dual] at e
    simpa only [Operators.G, dual_gradient, Real.inner_apply, mul_comm] using e
  · have e := hc.pairing
    rw [integral_prod _ hc.dual] at e
    simpa only [Operators.C, dual_curl] using e

-- claim: C2-T4.1@1
/-- Theorem 4.1, PDF pp. 15–16. The ambient integrals of D, G
and C reduce to the corresponding N, S and T interactions.
In each equation x lies in Ω and only y lies in the exterior.
All three exterior integrals are proved integrable. -/
theorem integral_identities (H : Domain P Ω)
    (ν : R n → R n → R k) (η : R n → R n → ℝ) (ξ : R n → R n → Vec3)
    (hd : Flux volume Ω P.D ν) (hg : Flux volume Ω P.G η) (hc : Flux volume Ω P.C ξ) :
    let μc := volume.restrict (P.exterior Ω)
    IntegrableOn (P.D.point μc ν) Ω ∧ IntegrableOn (P.G.point μc η) Ω ∧
    IntegrableOn (P.C.point μc ξ) Ω ∧
    (∫ x in Ω, P.D.point volume ν x) = (∫ x in Ω, P.D.point μc ν x) ∧
    (∫ x in Ω, P.G.point volume η x) = (∫ x in Ω, P.G.point μc η x) ∧
    (∫ x in Ω, P.C.point volume ξ x) = (∫ x in Ω, P.C.point μc ξ x) := by
  have hΩ := H.isOpen.measurableSet
  exact ⟨hd.exterior hΩ H.divergence, hg.exterior hΩ H.grad, hc.exterior hΩ H.rot,
    hd.integral hΩ H.divergence, hg.integral hΩ H.grad, hc.integral hΩ H.rot⟩

#print axioms adjoint_identities
#print axioms integral_identities

end NonLocalLib.Application.C2Complete

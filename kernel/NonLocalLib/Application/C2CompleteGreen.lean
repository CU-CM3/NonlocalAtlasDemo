module

public import NonLocalLib.Application.C2CompleteOperators
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-!
# C2 · All three integration by parts and Green formulas

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, PDF pp. 16–19. The test and trial roles are
those in the indexed statements. In (4.8a) the field ν has already
been replaced by Θ D∗v. In (4.9c) only u,w occur after exchanging
the two fields. The corresponding printed labels are not used as
additional variables.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {n k : ℕ} {P : Operators n k} {Ω : Set (R n)}

-- claim: C2-C4.1@1
/-- Corollary 4.1, equations (4.5a)–(4.5c).
The vector, scalar and cross-product adjoint terms all use
interior endpoint pairs. -/
theorem parts_identities (H : Domain P Ω)
    (u : R n → ℝ) (v : R n → R k) (w : R n → Vec3)
    (ν : R n → R n → R k) (η : R n → R n → ℝ) (ξ : R n → R n → Vec3)
    (hd : Tested volume Ω P.D u ν) (hg : Tested volume Ω P.G v η)
    (hc : Tested volume Ω P.C w ξ) :
    let μc := volume.restrict (P.exterior Ω)
    (∫ x in Ω, u x * P.D.point volume ν x) -
      (∫ x in Ω, ∫ y in Ω, ⟪P.D.dual u x y, ν x y⟫) =
      (∫ x in Ω, u x * P.D.point μc ν x) ∧
    (∫ x in Ω, ⟪v x, P.G.point volume η x⟫) -
      (∫ x in Ω, ∫ y in Ω, P.G.dual v x y * η x y) =
      (∫ x in Ω, ⟪v x, P.G.point μc η x⟫) ∧
    (∫ x in Ω, ⟪w x, P.C.point volume ξ x⟫) -
      (∫ x in Ω, ∫ y in Ω, ⟪P.C.dual w x y, ξ x y⟫) =
      (∫ x in Ω, ⟪w x, P.C.point μc ξ x⟫) := by
  have hΩ := H.isOpen.measurableSet
  refine ⟨?_, ?_, hc.parts hΩ H.rot⟩
  · simpa only [Real.inner_apply, mul_comm] using hd.parts hΩ H.divergence
  · simpa only [Real.inner_apply, mul_comm] using hg.parts hΩ H.grad

/-- Square tensor field acting on Euclidean vectors at an ordered pair. -/
abbrev Tensor (n k : ℕ) := R n → R n → Matrix (Fin k) (Fin k) ℝ

def matrix (A : Tensor n k) (x y : R n) : R k →ₗ[ℝ] R k := (A x y).toEuclideanLin

def scalar (θ : R n → R n → ℝ) (x y : R n) : ℝ →ₗ[ℝ] ℝ := θ x y • LinearMap.id

theorem scalar_apply (θ : R n → R n → ℝ) (x y : R n) (z : ℝ) :
    scalar θ x y z = θ x y * z := rfl

theorem matrix_symm {A : Tensor n k} (hA : ∀ x y, (A x y).IsSymm) (x y : R n) :
    (matrix A x y).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr (hA x y))

theorem scalar_symm (θ : R n → R n → ℝ) (x y : R n) :
    (scalar θ x y).IsSymmetric := by
  intro u v
  simp only [Real.inner_apply, scalar_apply]
  ring

-- claim: C2-C4.2@1
/-- Corollary 4.2, equations (4.8a)–(4.8c), in the indexed
two-field reading. The divergence and curl tensors are arbitrary
matrices, the gradient coefficient is scalar. Neither symmetry
nor positivity is used. -/
theorem first_green (H : Domain P Ω)
    (u v : R n → ℝ) (g h : R n → R k) (w z : R n → Vec3)
    (A : Tensor n k) (θ : R n → R n → ℝ) (B : Tensor n 3)
    (hd : Tested volume Ω P.D u (P.D.coflux (matrix A) v))
    (hg : Tested volume Ω P.G g (P.G.coflux (scalar θ) h))
    (hc : Tested volume Ω P.C w (P.C.coflux (matrix B) z)) :
    let μc := volume.restrict (P.exterior Ω)
    let ν := fun x y => matrix A x y (P.D.dual v x y)
    let η := fun x y => θ x y * P.G.dual h x y
    let ξ := fun x y => matrix B x y (P.C.dual z x y)
    (∫ x in Ω, u x * P.D.point volume ν x) -
      (∫ x in Ω, ∫ y in Ω, ⟪P.D.dual u x y, matrix A x y (P.D.dual v x y)⟫) =
      (∫ x in Ω, u x * P.D.point μc ν x) ∧
    (∫ x in Ω, ⟪g x, P.G.point volume η x⟫) -
      (∫ x in Ω, ∫ y in Ω, θ x y * P.G.dual g x y * P.G.dual h x y) =
      (∫ x in Ω, ⟪g x, P.G.point μc η x⟫) ∧
    (∫ x in Ω, ⟪w x, P.C.point volume ξ x⟫) -
      (∫ x in Ω, ∫ y in Ω, ⟪P.C.dual w x y, matrix B x y (P.C.dual z x y)⟫) =
      (∫ x in Ω, ⟪w x, P.C.point μc ξ x⟫) := by
  obtain ⟨d, s, r⟩ := parts_identities H u g w _ _ _ hd hg hc
  refine ⟨d, ?_, r⟩
  have e : ∀ x y, θ x y * P.G.dual g x y * P.G.dual h x y =
      P.G.dual g x y * (P.G.coflux (scalar θ) h x y) := by
    intro x y
    rw [coflux, scalar_apply]
    ring
  simp_rw [e]
  exact s

-- claim: C2-C4.3@1
/-- Corollary 4.3, equations (4.9a)–(4.9c), in the indexed
two-field reading. Each tensor is symmetric as a matrix for a
fixed pair. No endpoint permutation is assumed for any coefficient,
and the scalar branch carries no symmetry hypothesis. -/
theorem second_green (H : Domain P Ω)
    (u v : R n → ℝ) (g h : R n → R k) (w z : R n → Vec3)
    (A : Tensor n k) (θ : R n → R n → ℝ) (B : Tensor n 3)
    (hA : ∀ x y, (A x y).IsSymm) (hB : ∀ x y, (B x y).IsSymm)
    (hd : Tested volume Ω P.D u (P.D.coflux (matrix A) v))
    (hd' : Tested volume Ω P.D v (P.D.coflux (matrix A) u))
    (hg : Tested volume Ω P.G g (P.G.coflux (scalar θ) h))
    (hg' : Tested volume Ω P.G h (P.G.coflux (scalar θ) g))
    (hc : Tested volume Ω P.C w (P.C.coflux (matrix B) z))
    (hc' : Tested volume Ω P.C z (P.C.coflux (matrix B) w)) :
    let μc := volume.restrict (P.exterior Ω)
    let ν := P.D.coflux (matrix A)
    let η := P.G.coflux (scalar θ)
    let ξ := P.C.coflux (matrix B)
    (∫ x in Ω, u x * P.D.point volume (ν v) x - v x * P.D.point volume (ν u) x) =
      (∫ x in Ω, u x * P.D.point μc (ν v) x - v x * P.D.point μc (ν u) x) ∧
    (∫ x in Ω, ⟪g x, P.G.point volume (η h) x⟫ - ⟪h x, P.G.point volume (η g) x⟫) =
      (∫ x in Ω, ⟪g x, P.G.point μc (η h) x⟫ - ⟪h x, P.G.point μc (η g) x⟫) ∧
    (∫ x in Ω, ⟪w x, P.C.point volume (ξ z) x⟫ - ⟪z x, P.C.point volume (ξ w) x⟫) =
      (∫ x in Ω, ⟪w x, P.C.point μc (ξ z) x⟫ - ⟪z x, P.C.point μc (ξ w) x⟫) := by
  have hΩ := H.isOpen.measurableSet
  refine ⟨?_, reciprocity hΩ H.grad (scalar_symm θ) hg hg',
    reciprocity hΩ H.rot (matrix_symm hB) hc hc'⟩
  simpa only [Real.inner_apply, mul_comm] using
    reciprocity hΩ H.divergence (matrix_symm hA) hd hd'

#print axioms parts_identities
#print axioms first_green
#print axioms second_green

end NonLocalLib.Application.C2Complete

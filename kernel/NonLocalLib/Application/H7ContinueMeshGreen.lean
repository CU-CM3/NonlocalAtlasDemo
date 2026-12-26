module

public import NonLocalLib.Application.H7ContinueMeshFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Gauss identities for smooth Dirichlet tests on a polytope
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

/-- Weak coordinate divergence identity and flat faces of the bounded
polytope. Surface measure ignores lower-dimensional edges. -/
structure Polytope (d : ℕ) where
  body : Set (Plane d)
  compact : IsCompact body
  convex : Convex ℝ body
  interior_nonempty : (interior body).Nonempty
  surface : Measure (Plane d)
  normal : Plane d → Plane d
  flat : ∀ᵐ x ∂surface, ∀ i j, ∀ᶠ s : ℝ in 𝓝 0,
    x+s • tangent (normal x) i j ∈ frontier body
  divergence : ∀ (i : Fin d) (g D : Plane d → ℝ), Continuous g → Continuous D →
    (∀ x, HasDerivAt (fun t : ℝ => g (x + t • EuclideanSpace.single i 1)) (D x) 0) →
    Integrable (fun x => g x * normal x i) surface ∧
    (∫ x in body, D x) = ∫ x, g x * normal x i ∂surface

/-- Third-order Dirichlet tests on the closed polytope.
The index on a partial derivative is the coordinate of its direction. -/
structure DirichletTest (R : Polytope d) extends Jet d where
  zero : ∀ x ∈ frontier R.body, value x = 0
  symm : ∀ x i j, second x i j = second x j i
  partial_grad : ∀ x i j, HasDerivAt
    (fun t : ℝ => grad (x+t • EuclideanSpace.single j 1) i) (second x i j) 0
  third : Plane d → Fin d → Fin d → Fin d → ℝ
  third_cont : ∀ i j k, Continuous (fun x => third x i j k)
  commute : ∀ x i j k, third x i j k = third x k j i
  partial_second : ∀ x i j k, HasDerivAt
    (fun t : ℝ => second (x+t • EuclideanSpace.single k 1) i j) (third x i j k) 0

variable {R : Polytope d}

theorem DirichletTest.by_parts (f : DirichletTest R) (i j k l : Fin d) :
    Integrable (fun x => f.grad x i * f.second x k l * R.normal x j) R.surface ∧
    (∫ x in R.body, f.second x i j * f.second x k l) +
      (∫ x in R.body, f.grad x i * f.third x k l j) =
      ∫ x, f.grad x i * f.second x k l * R.normal x j ∂R.surface := by
  have hg : Continuous (fun x => f.grad x i) :=
    (EuclideanSpace.proj i).continuous.comp f.grad_cont
  have h₁ : Continuous (fun x => f.second x i j * f.second x k l) := (f.second_cont i j).mul (f.second_cont k l)
  have h₂ : Continuous (fun x => f.grad x i * f.third x k l j) := hg.mul (f.third_cont k l j)
  rw [← integral_add (h₁.continuousOn.integrableOn_compact R.compact)
    (h₂.continuousOn.integrableOn_compact R.compact)]
  apply R.divergence j _ _ (hg.mul (f.second_cont k l)) (h₁.add h₂)
  intro x
  have hh := (f.partial_grad x i j).mul (f.partial_second x k l j)
  simp only [zero_smul,add_zero] at hh
  exact hh

def DirichletTest.flux (f : DirichletTest R) (i j : Fin d) (x : Plane d) :=
  f.grad x i * f.second x j j * R.normal x i - f.grad x i * f.second x i j * R.normal x j

theorem DirichletTest.balance (f : DirichletTest R) (i j : Fin d) :
    (∫ x in R.body, f.second x i i * f.second x j j) -
      (∫ x in R.body, (f.second x i j)^2) = ∫ x, f.flux i j x ∂R.surface := by
  obtain ⟨ha,he⟩ := f.by_parts i i j j
  obtain ⟨hb,hg⟩ := f.by_parts i j i j
  simp_rw [flux,integral_sub ha hb,← he,← hg,sq,f.commute _ j j i]
  abel

theorem DirichletTest.flux_sum (f : DirichletTest R) (i j : Fin d) :
    (∫ x, f.flux i j x ∂R.surface) = -(∫ x, f.flux j i x ∂R.surface) := by
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [R.flat] with x hx
  have hf := f.toJet.flat x (R.normal x) i j (f.symm _ _ _)
    ((hx i j).mono fun _ hs => f.zero _ hs)
  rw [flux,flux,f.symm x j i]
  exact cancellation hf.1 hf.2

#print axioms DirichletTest.flux_sum

end NonLocalLib.Application.H7Continue

module

public import NonLocalLib.Kernel.ImplicitEnergy

/-!
# E5 · Fractional porous medium flow via harmonic extension

De Pablo, Quirós, Rodríguez and Vázquez, Theorems 3.1 and 3.2,
PDF pp. 10–13. Use boundary volume for μ and extension-domain
volume for ν. U is the difference of extensions, G the magnitude
of its gradient. For an energy test G is the gradient magnitude
of one extension. Nonlinear powers preserve the sign.
-/

public section
namespace NonLocalLib.Application.E5
open MeasureTheory NonLocalLib.Kernel ImplicitFlow OrderGap

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u v f g : X → ℝ} {U G : Y → ℝ} {m : ℝ}

-- claim: E5-t3-1@1
/-- Inequality (3.10) and its order consequence. From the elliptic
weak inequalities for a concrete family of smooth sign tests, prove
the positive-part estimate and a.e. comparison for arbitrary m > 0.
Construction of the harmonic extensions is outside this step. -/
theorem halfSpace (hm : 0 < m) (s : Step μ ν m u v f g (fun _ => 1) U G) :
    gap μ u v ≤ gap μ f g ∧ (f ≤ᵐ[μ] g → u ≤ᵐ[μ] v) :=
  ⟨resolvent hm s,comparison hm s⟩

#print axioms halfSpace

-- claim: E5-t3-2@1
/-- From the implicit grid tests and strong L¹ convergence, prove
(3.12) and order preservation in the limit. Initial data may also
be approximated in L¹. The construction of a converging discretization
and the weak-solution identity in continuous time are separate. -/
theorem implicitComparison {P Q : ℕ → ℕ → X → ℝ} {N : ℕ → ℕ} (hm : 0 < m)
    (s : Approximation μ ν m u v f g P Q N) :
    gap μ u v ≤ gap μ f g ∧ (f ≤ᵐ[μ] g → u ≤ᵐ[μ] v) :=
  ImplicitFlow.limit hm s

#print axioms implicitComparison

-- claim: E5-t3-2@1
/-- Derive (3.13) and the total discrete dissipation estimate using
the signed pressure as test. The time step is constant here. Finite
integrals and the tested weak inequalities are required. -/
theorem dissipation {P : ℕ → X → ℝ} {H : ℕ → Y → ℝ} {N : ℕ} (hm : 0 < m) (τ : ℝ)
    (tests : ∀ k, k < N → TestedEnergy μ ν m (P (k+1)) (P k) (fun _ => τ) (H k)) :
    (∀ k, k < N → τ * (∫ y, H k y ^ 2 ∂ν) + storage μ m (P (k+1)) ≤ storage μ m (P k)) ∧
    (∑ k ∈ Finset.range N, τ * ∫ y, H k y ^ 2 ∂ν) + storage μ m (P N) ≤ storage μ m (P 0) := by
  have eq (k : ℕ) : bulk ν (fun _ => τ) (H k) = τ * (∫ y, H k y ^ 2 ∂ν) :=
    integral_const_mul _ _
  constructor
  · intro k hk
    rw [← eq k]
    exact (budget hm (tests k hk)).2
  · simpa only [eq] using accumulated (ρ := fun _ _ => τ) hm tests

#print axioms dissipation

end NonLocalLib.Application.E5

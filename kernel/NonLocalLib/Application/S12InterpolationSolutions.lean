module

public import NonLocalLib.Application.S12InterpolationExtension
public import NonLocalLib.Application.S12InterpolationLocalTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Error in the computed displacement, conditional on stability

Leng et al., arXiv:2001.00649v2 (2020), Theorem 4.8
on pp. 19–20, Theorem 4.10 on pp. 20–21, and Theorem
5.6 on p. 28. These are proof steps. The inverse stability
bound remains an explicit premise, with K to be held fixed
along the relevant family of meshes. The estimates apply
to given solutions of (27) and (28).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

open scoped NNReal

variable [Nonempty ι] {ρ : ℝ → ℝ≥0} {μ lam : ℝ} {F₀ : Displacement ι}

-- claim: S12-T4.8@2
/-- Theorem 4.8 after the inverse stability estimate in
Theorem 4.1. The exact solution is represented by its
zero extension. C⁴ and the derivative bound are needed
only on the open 2δ collar including Ω. Uniform fourth
bounds supply the lower-order constants as well.
The numerical displacement is project h V. -/
theorem nonlocal_solution_error (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (hr : 0 ≤ R) (ho : MeasurableSet Ω)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (z : ExteriorZero Ω U) (d : ∀ j, ContDiffOn ℝ 4 (U j) (collar Ω δ))
    (b : FourthOn (collar Ω δ) U B) (hb : 0 ≤ B)
    (pde : ∀ i, ∀ x ∈ Ω, -exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U i x = F i x)
    (stab : Stability (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) K) (hk : 0 ≤ K)
    (v : InteriorArray h Ω V)
    (sol : Collocation (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) V F) :
    ErrorBound h Ω U V
      (transferConstant ι R H₀ K (B*(2*R+1)^2) B
        (coeff ι (bondScale ι μ) (lam-μ)) 0 * Hmax^2) := by
  have q := model_bonds hd hρ eq
  have a := model_angular hd hρ eq
  have j := extend_jet hd z d b hb
  have b₂ := z.second j hb hr bounded
  apply transfer (W := exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U)
    m le hp bounded ho q a j hb b₂ (by positivity)
    (exterior_match z v).homogeneous stab hk sol (coeff_nonneg _ _ _)
    le_rfl le_rfl (jet_consistency m q a j hb _ _)
  intro i k hΩ
  rw [← pde i _ hΩ,add_neg_cancel,abs_zero,zero_mul]

-- claim: S12-T4.10@2
/-- Theorem 4.10 after Theorem 4.1, for a prescribed
smooth extension of the local solution. Exterior grid
values agree, while the loads can differ by E δ².
The second and fourth partial bounds are for the extension. -/
theorem local_solution_error (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (d : ∀ j, ContDiff ℝ 4 (U j)) (b : ∀ j, Order4 (U j) B) (hb : 0 ≤ B)
    (b₂ : ∀ j, Order2 (U j) M) (hm : 0 ≤ M)
    (z : ExteriorMatch h Ω U V)
    (pde : LocalProblem Ω μ lam U F₀)
    (load : CompatibleLoads Ω δ E F F₀) (he : 0 ≤ E)
    (stab : Stability (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) K) (hk : 0 ≤ K)
    (sol : Collocation (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) V F) :
    ErrorBound h Ω U V
      (transferConstant ι R H₀ K M B (totalCoeff ι μ lam) E * (Hmax^2+δ^2)) :=
  local_transfer m le hp bounded ho (model_bonds hd hρ eq) (model_angular hd hρ eq)
    d b hb b₂ hm z pde load he stab hk sol

variable {κ : Type*} [Fintype κ] {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}

-- claim: S12-T5.6@2
/-- Theorem 5.6 after Theorem 5.1, under the same explicit
extension and data conditions as local_solution_error.
For the paper's refinement path the supplied stability
constant must work at its fixed δ/hmax ratio. The stencil
is invariant under independent coordinate sign changes.
The discrete equations use the finite sums of (28). -/
theorem finite_solution_error (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ) (a : Rule ρ Z ω)
    (d : ∀ j, ContDiff ℝ 4 (U j)) (b : ∀ j, Order4 (U j) B) (hb : 0 ≤ B)
    (b₂ : ∀ j, Order2 (U j) M) (hm : 0 ≤ M)
    (z : ExteriorMatch h Ω U V)
    (pde : LocalProblem Ω μ lam U F₀)
    (load : CompatibleLoads Ω δ E F F₀) (he : 0 ≤ E)
    (stab : Stability (quadrature δ ρ Z ω) h Ω (bondScale ι μ) (lam-μ) K) (hk : 0 ≤ K)
    (sol : ∀ i k, lattice h k ∈ Ω →
      -projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) V i
        (lattice h k) = F i (lattice h k)) :
    ErrorBound h Ω U V
      (transferConstant ι R H₀ K M B (totalCoeff ι μ lam) E * (Hmax^2+δ^2)) := by
  have q := a.bonds hd hρ eq
  apply local_transfer m le hp bounded ho q (a.angular hd hρ eq) d b hb b₂ hm
    z pde load he stab hk
  unfold quadrature at q
  rw [projectedSum_eq q] at sol
  exact sol

#print axioms nonlocal_solution_error
#print axioms local_solution_error
#print axioms finite_solution_error

end NonLocalLib.Application.S12.Interpolation

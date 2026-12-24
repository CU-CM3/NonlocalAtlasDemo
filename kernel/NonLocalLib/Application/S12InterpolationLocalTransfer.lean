module

public import NonLocalLib.Application.S12InterpolationTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Local data and exterior compatibility for the two schemes

For Theorems 4.10 and 5.6 the comparison argument uses
a specified smooth extension U of the local solution.
Matching exterior coefficients and a load error bounded
by E δ² are independent assumptions. No implication from
the local Dirichlet condition to either is used.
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

variable {μ lam : ℝ} {F₀ : Displacement ι}

/-- The prescribed local and discrete loads may be the same
(E = 0), or differ by a bounded quadratic correction. -/
def CompatibleLoads (Ω : Set (ι → ℝ)) (δ E : ℝ) (F F₀ : Displacement ι) : Prop :=
  ∀ i, ∀ x ∈ Ω, |F i x - F₀ i x| ≤ E*δ^2

def LocalProblem (Ω : Set (ι → ℝ)) (μ lam : ℝ) (U F₀ : Displacement ι) : Prop :=
  ∀ i, ∀ x ∈ Ω, -navier μ lam U i x = F₀ i x

theorem local_transfer (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, ContDiff ℝ 4 (U j)) (b : ∀ j, Order4 (U j) B) (hb : 0 ≤ B)
    (b₂ : ∀ j, Order2 (U j) M) (hm : 0 ≤ M)
    (z : ExteriorMatch h Ω U V)
    (pde : LocalProblem Ω μ lam U F₀)
    (load : CompatibleLoads Ω δ E F F₀) (he : 0 ≤ E)
    (stab : Stability ν h Ω (bondScale ι μ) (lam-μ) K) (hk : 0 ≤ K)
    (sol : Collocation ν h Ω (bondScale ι μ) (lam-μ) V F) :
    ErrorBound h Ω U V
      (transferConstant ι R H₀ K M B (totalCoeff ι μ lam) E * (Hmax^2+δ^2)) := by
  have j : ∀ i, Jet (U i) B := fun i => ⟨d i,b i⟩
  apply transfer (W := navier μ lam U) m le hp bounded ho q a j hb b₂ hm
    z.homogeneous stab hk sol (totalCoeff_nonneg _ _ _) he
    (le_add_of_nonneg_right (sq_nonneg _)) (collocation_local m q a j hb μ lam)
  intro i k hΩ
  have e := load i _ hΩ
  rw [← pde i _ hΩ,sub_neg_eq_add,add_comm] at e
  exact e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) he)

#print axioms local_transfer

end NonLocalLib.Application.S12.Interpolation

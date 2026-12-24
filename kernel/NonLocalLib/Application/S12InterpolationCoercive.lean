module

public import NonLocalLib.Application.S12InterpolationSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Coercivity in the actual collocation coefficients

Both terms have the physical sign for μ > 0 and λ ≥ μ.
The coefficient estimate is uniform in the quadrature
rule, the horizon and the mesh under fixed upper bounds
on horizon and mesh widths.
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

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

variable {α β : ℝ}

def diagonalFloor (ι : Type*) [Fintype ι] (α : ℝ) := α * (1/3:ℝ)^Fintype.card ι

theorem diagonalFloor_pos (ι : Type*) [Fintype ι] (ha : 0 < α) :
    0 < diagonalFloor ι α := by unfold diagonalFloor; positivity

omit [DecidableEq ι] in
theorem operator_split (ν : Measure (ι → ℝ)) (h : ι → ℝ) (S : Finset (ι → ℤ))
    (U : Displacement ι) (α β : ℝ) :
    siteProduct h S U (-projectedOp ν h α β U) =
      α * siteProduct h S U (-bonds ν (project h U)) +
        β * siteProduct h S U (-appliedGradient ν h (divergence ν (project h U))) := by
  simp only [siteProduct,Finset.mul_sum,← Finset.sum_add_distrib,Pi.neg_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro i _
  unfold projectedOp appliedGradient
  ring

theorem site_coercive (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ) (cap : δ ≤ δ₀)
    (a : SiteSet h Ω S) (z : InteriorArray h Ω U) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    diagonalFloor ι α * siteSquare h S U ≤
      chainConstant ι R H₀ δ₀ * siteProduct h S U (-projectedOp ν h α β U) := by
  have p := bond_stability m le hp hr bounded q cap a z
  have n := grad_div_nonneg m le hp q hd bounded a z
  rw [operator_split,diagonalFloor,mul_assoc]
  exact (mul_le_mul_of_nonneg_left p ha).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hb n)) (chain_nonneg _ _ _ _)))

omit [DecidableEq ι] in
theorem site_young (h : ι → ℝ) (S : Finset (ι → ℤ)) (U V : Displacement ι)
    (A D : ℝ) : 2*A*D*siteProduct h S U V ≤
      A^2*siteSquare h S U + D^2*siteSquare h S V := by
  simp only [siteProduct,siteSquare,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (A*U i (lattice h p) - D*V i (lattice h p))]

omit [DecidableEq ι] in
theorem site_inverse {A D : ℝ} (ha : 0 ≤ A)
    (e : A*siteSquare h S U ≤ D*siteProduct h S U V) :
    A^2*siteSquare h S U ≤ D^2*siteSquare h S V := by
  have p := mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
  linarith only [p,site_young h S U V A D]

#print axioms site_coercive
#print axioms site_inverse

end NonLocalLib.Application.S12.Interpolation

module

public import NonLocalLib.Application.S12InterpolationInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The Navier limit and pointwise consistency

With the Lamé coefficients from p. 6, the two limiting
blocks combine to μ Δu + (μ+λ) ∇div u. All error
constants are explicit. They are independent of the
horizon and the number and spacing of quadrature sites.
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

variable {δ : ℝ} {U : Displacement ι}

def navier (μ lam : ℝ) (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  μ*lap (U i) x + (μ+lam)*gradDiv U i x

def localCoeff (ι : Type*) [Fintype ι] (μ lam : ℝ) :=
  |bondScale ι μ| * dim ι^6 + |lam-μ| * (dim ι^7+dim ι^5)

theorem localCoeff_nonneg (ι : Type*) [Fintype ι] (μ lam : ℝ) :
    0 ≤ localCoeff ι μ lam := by
  have hd := dim_nonneg ι
  unfold localCoeff
  positivity

theorem navier_sum (μ lam : ℝ) (U : Displacement ι) (i : ι) (x : ι → ℝ) :
    bondScale ι μ * limitingBonds U i x + (lam-μ)*gradDiv U i x =
      navier μ lam U i x := by
  have hd := dim_nonneg ι
  unfold bondScale limitingBonds navier
  field_simp
  ring

theorem exact_local (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B)
    (μ lam : ℝ) (i : ι) (x : ι → ℝ) :
    |exactOp ν (bondScale ι μ) (lam-μ) U i x - navier μ lam U i x| ≤
      localCoeff ι μ lam * B * δ^2 := by
  rw [exactOp,← navier_sum,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (bonds_local q a d hb i x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (divergence_local q d hb i x).2
      (abs_nonneg _))).trans_eq (by unfold localCoeff;ring)

def totalCoeff (ι : Type*) [Fintype ι] (μ lam : ℝ) :=
  coeff ι (bondScale ι μ) (lam-μ) + localCoeff ι μ lam

theorem totalCoeff_nonneg (ι : Type*) [Fintype ι] (μ lam : ℝ) :
    0 ≤ totalCoeff ι μ lam := add_nonneg (coeff_nonneg _ _ _) (localCoeff_nonneg _ _ _)

theorem collocation_local (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (μ lam : ℝ) (i : ι) (x : ι → ℝ) :
    |projectedOp ν h (bondScale ι μ) (lam-μ) U i x - navier μ lam U i x| ≤
      totalCoeff ι μ lam * B * (Hmax^2 + δ^2) := by
  refine (abs_sub_le _ (exactOp ν (bondScale ι μ) (lam-μ) U i x) _).trans ?_
  refine (add_le_add (jet_consistency m q a d hb _ _ i x)
    (exact_local q a d hb _ _ i x)).trans ?_
  have h₁ := coeff_nonneg ι (bondScale ι μ) (lam-μ)
  have h₂ := localCoeff_nonneg ι μ lam
  rw [totalCoeff,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hb) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) hb) (sq_nonneg _))

#print axioms exact_local
#print axioms collocation_local

end NonLocalLib.Application.S12.Interpolation

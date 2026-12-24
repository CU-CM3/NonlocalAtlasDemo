module

public import NonLocalLib.Application.S12InterpolationSlices
public import NonLocalLib.Application.S12InterpolationRuleAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Finite sums and the atomic integral notation

The quasi-discrete bond operator here uses the one-sided
increment of (14). The divergence and gradient use the
same weighted sites, as in (15) and (17). Reflection gives
the exact equality to the centered atomic notation for
both (18) and its two-projection collocation variant.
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

open scoped NNReal ENNReal

variable {δ : ℝ} {κ : Type*} [Fintype κ]
variable {Y : κ → ι → ℝ} {W : κ → ℝ≥0}

def sumGrad (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (i : ι) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑ p, (W p : ℝ) * (Y p i * (u (x+Y p)-u x))

def sumDiv (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (U : Displacement ι) (x : ι → ℝ) :=
  ∑ j, sumGrad Y W j (U j) x

def sumBonds (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (U : Displacement ι)
    (i : ι) (x : ι → ℝ) :=
  ∑ j, ∑ p, (W p : ℝ)*((Y p i*Y p j / lengthSq (Y p))*(U j (x+Y p)-U j x))

def sumOp (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (α β : ℝ)
    (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  α * sumBonds Y W U i x + β * sumGrad Y W i (sumDiv Y W U) x

def projectedSum (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (h : ι → ℝ) (α β : ℝ)
    (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  α * sumBonds Y W (project h U) i x + β * sumGrad Y W i (RK h (sumDiv Y W (project h U))) x

omit [DecidableEq ι] in
theorem atomic_finite (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (f : ScalarMap ι) :
    Integrable f (atomic Y W) := by
  apply integrable_finsetSum_measure.mpr
  exact fun p _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top

omit [DecidableEq ι] in
theorem sumGrad_eq (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (i : ι) (u : ScalarMap ι) :
    sumGrad Y W i u = gradOp (atomic Y W) i u := by
  funext x
  exact (atomic_formula Y W (gradRow i u x)).symm

omit [DecidableEq ι] in
theorem sumDiv_eq (Y : κ → ι → ℝ) (W : κ → ℝ≥0) (U : Displacement ι) :
    sumDiv Y W U = divergence (atomic Y W) U := by
  funext x
  simp only [sumDiv,divergence,sumGrad_eq]

theorem sumBonds_eq (q : SymmetricBonds (atomic Y W) δ) (U : Displacement ι) :
    sumBonds Y W U = bonds (atomic Y W) U := by
  funext i x
  apply Finset.sum_congr rfl
  intro j _
  exact (atomic_formula Y W (directRow i j (U j) x)).symm.trans
    (average_law q (atomic_finite _ _ _) (atomic_finite _ _ _) (direct_average i j (U j) x))

theorem sumOp_eq (q : SymmetricBonds (atomic Y W) δ) (α β : ℝ) (U : Displacement ι) :
    sumOp Y W α β U = exactOp (atomic Y W) α β U := by
  funext i x
  rw [sumOp,exactOp,sumBonds_eq q,sumGrad_eq,sumDiv_eq]

theorem projectedSum_eq (q : SymmetricBonds (atomic Y W) δ)
    (h : ι → ℝ) (α β : ℝ) (U : Displacement ι) :
    projectedSum Y W h α β U = projectedOp (atomic Y W) h α β U := by
  funext i x
  rw [projectedSum,projectedOp,sumBonds_eq q,sumGrad_eq,sumDiv_eq]

#print axioms sumOp_eq
#print axioms projectedSum_eq

end NonLocalLib.Application.S12.Interpolation

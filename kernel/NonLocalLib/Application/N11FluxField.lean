module
public import NonLocalLib.Application.N11Exterior
public import NonLocalLib.Application.N11P1Bounds
public import NonLocalLib.Kernel.SliceCells
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · A radial field regularized strictly inside one cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Normal
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}

def powerWeight (t : ℝ) (x y : Space d) := (‖x-y‖^2) ^ (-((d:ℝ)+t)/2)

theorem radial (t : ℝ) (x y : Space d) :
    powerWeight t x y = ‖x-y‖ ^ (-((d:ℝ)+t)) := by
  rw [powerWeight,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

theorem kernel_eq (t : ℝ) (x y : Space d) :
    powerWeight t x y = (dist x y ^ ((d:ℝ)+t))⁻¹ := by
  rw [radial,Real.rpow_neg (norm_nonneg _),dist_eq_norm]

def bare (e : Space d) (t : ℝ) (x y : Space d) :=
  ⟪e,x-y⟫ * powerWeight t x y

def regular (e : Space d) (t : ℝ) (b : ContDiffBump x) (y : Space d) :=
  (1-b y)*bare e t x y

theorem bare_measurable (e : Space d) (t : ℝ) (x : Space d) :
    Measurable (bare e t x) := by
  unfold bare powerWeight
  fun_prop

theorem regular_outside (e : Space d) (t : ℝ) (b : ContDiffBump x)
    (h : b.rOut ≤ dist y x) :
    regular e t b y = bare e t x y := by
  rw [regular,b.zero_of_le_dist h,sub_zero,one_mul]

theorem smooth (e : Space d) (t : ℝ) (b : ContDiffBump x) :
    ContDiff ℝ 1 (regular e t b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : x = y
  · subst y
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)] with p hp
    change b p = 1 at hp
    simp [regular,hp]
  have hc : ContDiffAt ℝ 1 (fun v : Space d => x-v) y :=
    contDiffAt_const.sub contDiffAt_id
  have hp : ContDiffAt ℝ 1 (powerWeight t x) y :=
    (hc.norm_sq ℝ).rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul
    ((contDiffAt_const.inner ℝ hc).mul hp)

def slope (e : Space d) (t : ℝ) (b : ContDiffBump x) (y : Space d) :=
  fderiv ℝ (regular e t b) y e

theorem slope_cont (e : Space d) (t : ℝ) (b : ContDiffBump x) :
    Continuous (slope e t b) :=
  ((smooth e t b).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem point_deriv (e : Space d) (z : Screen e) (r : ℝ) :
    HasDerivAt (point e z) e r := by
  have hh := ((hasDerivAt_id' r).smul_const e).const_add z.val
  rw [one_smul] at hh
  exact hh

theorem regular_slope (e : Space d) (t : ℝ) (b : ContDiffBump x) :
    along e (regular e t b) (slope e t b) := by
  intro z r
  exact ((smooth e t b).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (point_deriv e z r)

#print axioms radial
#print axioms kernel_eq
#print axioms bare_measurable
#print axioms regular_outside
#print axioms smooth
#print axioms slope_cont
#print axioms point_deriv
#print axioms regular_slope

end NonLocalLib.Application.N11.Critical.Normal

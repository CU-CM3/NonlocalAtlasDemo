module
public import NonLocalLib.Application.N11FluxField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Exterior derivative and angular bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Normal
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}

variable {e : Space d}

def factor (e : Space d) (t : ℝ) (x y : Space d) :=
  -1 + ((d:ℝ)+t) * ⟪e,x-y⟫^2 / ‖x-y‖^2

theorem bare_deriv (he : ‖e‖ = 1) (t : ℝ) (z : Screen e) {r : ℝ}
    (hy : x ≠ point e z r) :
    HasDerivAt (fun v => bare e t x (point e z v))
      (factor e t x (point e z r)*powerWeight t x (point e z r)) r := by
  have hd := (point_deriv e z r).const_sub x
  have hn : 0 < ‖x-point e z r‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) 2
  have hl := (hasDerivAt_const r e).inner ℝ hd
  have hp := hd.norm_sq.rpow_const (p := -((d:ℝ)+t)/2) (Or.inl hn.ne')
  apply (hl.mul hp).congr_deriv
  simp only [inner_neg_right,inner_zero_left,add_zero,real_inner_self_eq_norm_sq,he,
    Real.rpow_sub hn,Real.rpow_one,real_inner_comm (x-point e z r) e,factor,powerWeight]
  ring

theorem explicit (he : ‖e‖ = 1) (t : ℝ) (b : ContDiffBump x) (hy : b.rOut < dist y x) :
    slope e t b y = factor e t x y * powerWeight t x y := by
  obtain ⟨⟨r,z⟩,h⟩ := (frame he).surjective y
  rw [frame_apply] at h
  subst y
  have hxy : x ≠ point e z r := (dist_pos.mp (b.rOut_pos.trans hy)).symm
  have hp := (isometry_point he z).continuous.dist (continuous_const (y:=x))
  apply (regular_slope e t b z r).unique
  apply (bare_deriv he t z hxy).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds hy)] with u hu
  exact regular_outside e t b (le_of_lt hu)

theorem factor_bound (he : ‖e‖ = 1) (ht : 0 < t) (x y : Space d) :
    |factor e t x y| ≤ 1 + ((d:ℝ)+t) := by
  have hi := abs_real_inner_le_norm e (x-y)
  rw [he,one_mul] at hi
  have hq := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hq
  have hp : 0 ≤ (d:ℝ)+t := by positivity
  have hm : ((d:ℝ)+t)*⟪e,x-y⟫^2 / ‖x-y‖^2 ≤ (d:ℝ)+t := by
    rw [mul_div_assoc]
    apply mul_le_of_le_one_right hp
    exact div_le_one_of_le₀ hq (sq_nonneg _)
  have hn : 0 ≤ ((d:ℝ)+t)*⟪e,x-y⟫^2 / ‖x-y‖^2 := by positivity
  rw [factor,abs_le]; constructor <;> linarith

#print axioms bare_deriv
#print axioms explicit
#print axioms factor_bound

end NonLocalLib.Application.N11.Critical.Normal

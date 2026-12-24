module

public import NonLocalLib.Application.N3EnergyFigureFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A uniform bound on every closed mesh cell

The primary values in Figure 1 are sampled at the cell
midpoints. The same limit holds on the whole bar if a
piecewise constant representative takes either of the
two neighboring values at an interface.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {N i : ℕ} {h x y : ℝ} {U : ℕ → ℝ}

theorem target_lipschitz (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |target x - target y| ≤ |x-y| := by
  have e : target x - target y = (x-y)*(1-x-y)*(x*(1-x)+y*(1-y)) := by
    unfold target
    ring
  have a : |1-x-y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have b : |x*(1-x)+y*(1-y)| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)))]
    nlinarith only [sq_nonneg (x-1/2),sq_nonneg (y-1/2)]
  rw [e,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) b).trans
    (mul_le_of_le_one_right (abs_nonneg _) a)

theorem nodal_bound (hh : h ≤ 1) (zh : 0 ≤ h) (hx : x ∈ J) :
    |curve h x - 2/3*target x| ≤ h^2 := by
  have q : (x-1/2)^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  have e : h^4 ≤ h^2 := by
    rw [show h^4 = h^2*h^2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ zh hh)
  have k := mul_le_mul_of_nonneg_left q (sq_nonneg h)
  unfold curve
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg h,k,e,pow_nonneg zh 4,
    mul_nonneg (sq_nonneg h) (sq_nonneg (x-1/2))]

theorem cell_bound (m : Mesh N h) (b : Balance N h U) (start : U 0 = 0)
    (hi : i < N) (hx : x ∈ Icc (wall h i) (wall h (i+1))) :
    |U i - 2/3*target x| ≤ 2*h := by
  have lo := hx.1
  have up := hx.2
  have dom : x ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact le_trans (by simp [wall]) ((wall_mono m (Nat.zero_le i)).trans lo)
    exact up.trans ((wall_mono m hi).trans (wall_end m).le)
  have hh : h ≤ 1 := by
    have e := (wall_mono m (show 1 ≤ N from Nat.succ_le_of_lt
      ((Nat.zero_le i).trans_lt hi))).trans (wall_end m).le
    simpa [wall] using e
  have near : |mid h i - x| ≤ h/2 := by
    rw [mid,abs_le]
    rw [wall_succ] at up
    constructor <;> linarith only [up,lo]
  have hm := mid_mem m hi
  have diff := (target_lipschitz (Ioo_subset_Icc_self hm) dom).trans near
  rw [anchored m b start i hi,height]
  refine (abs_sub_le _ (2/3*target (mid h i)) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)]
  linarith only [diff,nodal_bound hh m.pos.le hm,m.pos,
    mul_le_of_le_one_right m.pos.le hh]

#print axioms cell_bound

end NonLocalLib.Application.N3.Figure

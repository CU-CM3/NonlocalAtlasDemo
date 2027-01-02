module

public import NonLocalLib.Kernel.GaussianPacket
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A positive continuous mixture with separated Gaussian widths

Each component contributes the same amount to the second moment. The
total mass is finite and the density series is uniformly convergent.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.GaussianPacket

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Real Module
open scoped FourierTransform

def level (n : ℕ) : ℝ := ((n:ℝ)+1)^2
def width (n : ℕ) := exp (level n)
def weight (n : ℕ) := exp (-(2 * level n))
def mass := ∑' n, weight n
def part (n : ℕ) (x : ℝ) := weight n * spread (width n) x
def mix (x : ℝ) := ∑' n, part n x
def law (x : ℝ) := mass⁻¹ * mix x

theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity
theorem width_pos (n : ℕ) : 0 < width n := exp_pos _
theorem weight_pos (n : ℕ) : 0 < weight n := exp_pos _

theorem balance (n : ℕ) : weight n * width n ^ 2 = 1 := by
  unfold weight width
  rw [sq,← exp_add,← exp_add]
  ring_nf
  exact exp_zero

theorem majorant : Summable (fun n => 1 / level n) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
  simpa only [level,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem weights : Summable weight := by
  refine Summable.of_nonneg_of_le (fun n => (weight_pos n).le) (fun n => ?_) majorant
  rw [weight,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (level_pos n)
    (by linarith only [level_pos n,add_one_le_exp (2*level n)])

theorem mass_pos : 0 < mass :=
  weights.tsum_pos (fun n => (weight_pos n).le) 0 (weight_pos _)

theorem part_pos (n : ℕ) (x : ℝ) : 0 < part n x :=
  mul_pos (weight_pos n) (mul_pos (inv_pos.mpr (width_pos n)) (exp_pos _))

theorem part_cap (n : ℕ) (x : ℝ) : ‖part n x‖ ≤ weight n := by
  rw [Real.norm_eq_abs,abs_of_pos (part_pos _ _),part]
  apply mul_le_of_le_one_right (weight_pos n).le
  have hw : 1 ≤ width n := one_le_exp_iff.mpr (level_pos _).le
  exact (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hw)).trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _)))

theorem parts (x : ℝ) : Summable (fun n => part n x) :=
  weights.of_norm_bounded (fun n => part_cap n x)

theorem part_int (n : ℕ) : Integrable (part n) :=
  (spread_integrable (width_pos n)).const_mul _

theorem part_mass (n : ℕ) : (∫ x, part n x) = weight n := by
  unfold part
  rw [integral_const_mul,spread_mass (width_pos n),mul_one]

theorem law_positive (x : ℝ) : 0 < law x :=
  mul_pos (inv_pos.mpr mass_pos)
    ((parts x).tsum_pos (fun n => (part_pos n x).le) 0 (part_pos _ _))

theorem law_even (x : ℝ) : law (-x) = law x := by simp [law,mix,part,spread,base]

theorem law_continuous : Continuous law := by
  apply continuous_const.mul
  exact continuous_tsum (f:=part) (fun n => by unfold part spread base; fun_prop) weights part_cap

theorem law_unit : (∫ x, law x) = 1 := by
  have hn : Summable (fun n => ∫ x, ‖part n x‖) := by
    simp_rw [Real.norm_eq_abs,abs_of_pos (part_pos _ _),part_mass]
    exact weights
  unfold law mix
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm part_int hn]
  simp_rw [part_mass]
  exact inv_mul_cancel₀ mass_pos.ne'

end NonLocalLib.Kernel.GaussianPacket

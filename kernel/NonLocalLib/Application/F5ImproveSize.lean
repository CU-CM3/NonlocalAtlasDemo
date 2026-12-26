module

public import NonLocalLib.Application.F5ImproveMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the candidate normal is bounded away from zero
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def errorFactor (n : ℕ) (L : ℝ) := 8*broad n*L

theorem errorFactor_pos (n : ℕ) (hL : 0 < L) : 0 < errorFactor n L :=
  mul_pos (mul_pos (by norm_num) (broad_pos _)) hL

theorem UnitBand.inner (h : UnitBand E e ε) (hy : y ∈ closedBall (0:X) (3/8))
    (hz : y ∈ frontier E) : |axisHeight e y| ≤ ε := by
  rw [axisHeight_apply]
  exact h _ (closedBall_subset_ball (by norm_num) hy) hz

theorem Approx.normal_size (m : Approx b Ω E) (he : MeasurableSet E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hb : UnitBand E e ε)
    (hL : 0 < L) (hs : UniformSlope (radial (0:X) (1/4)) L)
    (hε : ε ≤ 1/(2*errorFactor n L))
    (harea : m.ratioArea 0 (3/4) ≤ 2*flatCost e) :
    flatCost e / 2 ≤ ‖m.newNormal e‖ := by
  have hP := flat_positive hu
  have hε' := hb.nn h₀
  have hh := m.small_weight he hP harea (probe_weight e e) (fun _ hy => probe_out _ _ hy)
    (mul_nonneg hε' hL.le) (by
      intro y hy hz
      rw [probe,abs_mul]
      have hv := (fderiv ℝ (radial 0 (1/4)) y).le_opNorm e
      rw [hu,mul_one,Real.norm_eq_abs] at hv
      exact mul_le_mul (hb.inner hy hz) (hv.trans (hs.1 y)) (abs_nonneg _) hε')
  have hd := (le_div_iff₀ (mul_pos zero_lt_two (errorFactor_pos n hL))).mp hε
  unfold errorFactor at hd
  have hq := real_inner_le_norm (m.newNormal e) e
  rw [m.newNormal_formula,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,mul_one] at hq
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (broad_pos n).le,
    mul_le_mul_of_nonneg_right hd hP.le]

#print axioms Approx.normal_size

end NonLocalLib.Application.F5.ClassicalArea

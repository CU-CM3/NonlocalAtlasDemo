module

public import NonLocalLib.Application.F5ImproveTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, localized absolute bounds from a single area ratio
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

theorem Approx.center_mass (m : Approx b Ω E) (hP : 0 < P)
    (h : m.ratioArea 0 (3/4) ≤ 2*P) :
    m.area (radial 0 (3/4)) ≤ 4*P := by
  rw [ratioArea,div_le_iff₀ (by positivity)] at h
  have hp : (3/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hp hP.le]

theorem Approx.small_weight (m : Approx b Ω E) (he : MeasurableSet E)
    (hP : 0 < P) (h : m.ratioArea 0 (3/4) ≤ 2*P)
    (hf : WeightFn f) (ho : ∀ y ∉ closedBall (0:X) (3/8), f y = 0)
    (hc : 0 ≤ C) (hb : ∀ y ∈ closedBall (0:X) (3/8), y ∈ frontier E → |f y| ≤ C) :
    |m.area f| ≤ 8*C*P := by
  have hr : (0:ℝ) < 3/4 := by norm_num
  have hi := m.center_mass hP h
  have hj := radial_weight (0:X) hr
  have hw (y : X) (hy : y ∈ closedBall (0:X) (3/8)) : 1/2 ≤ radial 0 (3/4) y :=
    radial_inner hr (by rwa [show (3/4:ℝ)/2 = 3/8 by norm_num])
  have hcomp : m.area f ≤ m.area ((2*C) • radial 0 (3/4)) := by
    refine m.mono_edge he (isCompact_closedBall 0 (3/8)) hf (hj.scale _) ?_ ?_
    · intro y hy
      rw [ho y hy,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (by positivity) (radial_nn _ _ _)
    intro y hy hz
    rw [Pi.smul_apply,smul_eq_mul]
    linarith [(abs_le.mp (hb y hy hz)).2,mul_le_mul_of_nonneg_left (hw y hy) hc]
  have hcomp' : m.area ((-2*C) • radial 0 (3/4)) ≤ m.area f := by
    refine m.mono_edge he (isCompact_closedBall 0 (3/8)) (hj.scale _) hf ?_ ?_
    · intro y hy
      rw [ho y hy,Pi.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (radial_nn _ _ _)
    intro y hy hz
    rw [Pi.smul_apply,smul_eq_mul]
    linarith [(abs_le.mp (hb y hy hz)).1,mul_le_mul_of_nonneg_left (hw y hy) hc]
  rw [m.area_scale hj] at hcomp hcomp'
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hi hc]

#print axioms Approx.small_weight

end NonLocalLib.Application.F5.ClassicalArea

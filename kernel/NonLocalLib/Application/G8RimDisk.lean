module

public import NonLocalLib.Application.G8DebiasStatement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Two labels near the boundary of a uniform disk
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

abbrev Plane := Vec 2

def Ω := ball (0 : Plane) 1

def μ : Measure Plane := (volume Ω)⁻¹ • volume.restrict Ω
def density := ((volume : Measure Plane).real Ω)⁻¹

theorem measure_pos : 0 < volume Ω := measure_ball_pos _ _ (by norm_num)
theorem measure_finite : volume Ω < ∞ := measure_ball_lt_top
theorem density_pos : 0 < density := inv_pos.mpr
  (ENNReal.toReal_pos measure_pos.ne' measure_finite.ne)

scoped instance prob : IsProbabilityMeasure μ := by
  constructor
  rw [μ,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel measure_pos.ne' measure_finite.ne]

theorem mass {x : Plane} {r : ℝ} (hr : 0 < r) (hx : ball x r ⊆ Ω) :
    μ.real (ball x r) = r^2 := by
  rw [Measure.real_def,μ,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr hx,volume.addHaar_ball x hr.le]
  have he : Module.finrank ℝ Plane = 2 := by simp [Plane,Vec]
  rw [he,← show Ω = ball (0 : Plane) 1 from rfl,← mul_assoc,mul_comm _ (ENNReal.ofReal _),
    mul_assoc,ENNReal.inv_mul_cancel measure_pos.ne' measure_finite.ne,
    mul_one,ENNReal.toReal_ofReal (by positivity)]

theorem inside : ∀ᵐ y ∂μ, y ∈ Ω := by
  rw [ae_iff,μ,smul_apply,smul_eq_mul]
  rw [show {y | y ∉ Ω} = Ωᶜ from rfl,Measure.restrict_apply (show MeasurableSet Ω from measurableSet_ball).compl,
    Set.compl_inter_self,measure_empty,mul_zero]

def axis : Plane := e 0
def along (a : ℝ) := a • axis
def right := along (15/16)
def left := along (-15/16)

theorem unit : ‖axis‖ = 1 := Debias.unit 0

theorem separation (a b : ℝ) : dist (along a) (along b) = |a-b| := by
  rw [dist_eq_norm,along,along,← sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs]

theorem labels : right ∈ Ω ∧ left ∈ Ω ∧ dist right left = 15/8 := by
  simp only [right,left,Ω,mem_ball,dist_zero_right,separation]
  norm_num [along,norm_smul,unit]

end NonLocalLib.Application.G8.Rim

module

public import NonLocalLib.Application.F5StationaryDifferentiate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, derivative of the normalized radial area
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

namespace Approx
variable (m : Approx b Ω E)

def ratioArea (x : X) (r : ℝ) := (r*m.area (radial x r))/r^n

theorem ratioArea_nn (x : X) (hr : 0 < r) : 0 ≤ m.ratioArea x r :=
  div_nonneg (mul_nonneg hr.le (m.area_pos (radial_weight _ hr) (fun y => radial_nn _ y _)))
    (pow_pos hr n).le

theorem power_rate (hr : 0 < r) (k : ℕ) :
    HasDerivAt (fun t : ℝ => t^k) ((k:ℝ)*r^k/r) r := by
  induction k with
  | zero => simpa using (hasDerivAt_const r (1:ℝ))
  | succ k ih =>
    simp only [pow_succ]
    convert ih.mul (hasDerivAt_id' r) using 1
    push_cast
    field_simp

theorem ratioArea_deriv (x : X) (hr : 0 < r) :
    HasDerivAt (m.ratioArea x) (m.area (rate x r)/r^n) r := by
  have hh := ((hasDerivAt_id' r).mul (m.differentiate x hr)).div (power_rate hr n)
    (pow_pos hr n).ne'
  rw [rate,m.area_add ((radial_weight x hr).scale _) (spread_weight x hr),
    m.area_scale (radial_weight x hr)]
  convert hh using 1 <;> try rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

#print axioms ratioArea_deriv

end Approx

end NonLocalLib.Application.F5.ClassicalArea

module

public import NonLocalLib.Application.F5PlaneAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous and single variations at a penalized maximum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

def score (f g : H → ℝ) (v : H) (A : ℝ) (y z : H) :=
  f y + g z - ⟪v,y⟫ - 2*A*‖y‖^2

def Peak (f g : H → ℝ) (v : H) (A k r : ℝ) (y z : H) :=
  ∀ a b : H, ‖a‖ < r → ‖b‖ < r →
    score f g v A (y+a) (z+b) - k*‖y+a-(z+b)‖^2 ≤ score f g v A y z - k*‖y-z‖^2

variable {k : ℝ}

theorem Peak.left (hr : 0 < r) (m : Peak f g v A k r y z) :
    Above f y (v + (4*A) • y + (2*k) • (y-z)) (2*A+k) := by
  filter_upwards [ball_mem_nhds (0:H) hr] with a ha
  have h := m a 0 (by simpa using ha) (by simpa)
  rw [add_zero,show y+a-z=y-z+a by abel] at h
  simp only [score,inner_add_right,norm_add_sq_real] at h
  simp only [inner_add_left,real_inner_smul_left]
  linarith

theorem Peak.right (hr : 0 < r) (m : Peak f g v A k r y z) :
    Above g z ((-2*k) • (y-z)) k := by
  filter_upwards [ball_mem_nhds (0:H) hr] with a ha
  have h := m 0 a (by simpa) (by simpa using ha)
  rw [add_zero,← sub_sub,norm_sub_sq_real] at h
  simp only [score] at h
  rw [real_inner_smul_left]
  linarith

theorem Peak.both (m : Peak f g v A k r y z) (w : H) (hw : ‖w‖ < r) :
    second f y w + second g z w ≤ 4*A*‖w‖^2 := by
  have h := m w w hw hw
  have hw' : ‖-w‖ < r := by simpa
  have i := m (-w) (-w) hw' hw'
  simp only [add_sub_add_right_eq_sub,score,inner_add_right,norm_add_sq_real,
    inner_neg_right,norm_neg] at h i
  simp only [second,sub_eq_add_neg] at *
  linarith

end NonLocalLib.Application.F5.Planar

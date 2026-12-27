module

public import NonLocalLib.Application.I3MomentHierarchy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kelvin change of coordinates gives bounded directional projections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def kelvin (z : X) := (‖z‖^2)⁻¹ • z

theorem kelvin_inv (z : X) : kelvin (kelvin z) = z := by
  by_cases hz : z = 0
  · simp [hz,kelvin]
  have hp := norm_pos_iff.mpr hz
  unfold kelvin
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_smul,
    show (((‖z‖^2)⁻¹ * ‖z‖)^2)⁻¹ * (‖z‖^2)⁻¹ = (1:ℝ) by field_simp,one_smul]

def coordinates (x : X) : X ≃ᵐ X where
  toFun y := inverted x y
  invFun z := kelvin z + x
  left_inv y := by
    change kelvin (kelvin (y-x)) + x = y
    rw [kelvin_inv,sub_add_cancel]
  right_inv z := by
    change kelvin (kelvin z + x - x) = z
    rw [add_sub_cancel_right,kelvin_inv]
  measurable_toFun := by change Measurable (inverted x); unfold inverted;fun_prop
  measurable_invFun := by change Measurable (fun z => kelvin z + x); unfold kelvin;fun_prop

theorem direction_bound (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : X, u y ≠ 0 → |⟪inverted x y,v⟫| ≤ B := by
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hu.op x hx
  refine ⟨r⁻¹ * ‖v‖,by positivity,fun y hy => ?_⟩
  have hr' : r ≤ ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt fun he => hy (hu.zero y (hR (mem_ball.mpr he)))
  have hp := hr.trans_le hr'
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [inverted,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine le_trans (le_of_eq ?_) (inv_anti₀ hr hr')
  field_simp

theorem density_int (hu : Gap u Ω) (hx : x ∈ Ω) (hd : (n:ℝ) < d) :
    Integrable (density u d x) := by
  rw [show density u d x = term u d 0 0 x by funext y;simp [term,density]]
  exact term_int hu hx 0
    (by simpa using hd : (n:ℝ) < d-((0:ℕ):ℝ))

end NonLocalLib.Application.I3.Moment

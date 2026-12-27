module

public import NonLocalLib.Application.E8BoundaryAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale the order-two increment budget to a layer of given width
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

open E12Energy (radial gain gain_int)

def budget (n : ℕ) (s : ℝ) := ∫ h : Space n, gain 2 ((n:ℝ)+2*s) h

theorem budget_nn (n : ℕ) (s : ℝ) : 0 ≤ budget n s :=
  integral_nonneg fun h => by
    unfold gain radial
    exact mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (le_min (norm_nonneg _) one_pos.le) _)

def taperCost (s δ : ℝ) (h : X) :=
  ‖h‖^(-((n:ℝ)+2*s)) * min (‖h‖/δ) 1 ^ 2

theorem taper_nn (s δ : ℝ) (h : X) : 0 ≤ taperCost s δ h :=
  mul_nonneg (rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)

theorem dilate (s : ℝ) (hd : 0 < δ) :
    taperCost (n:=n) s δ =
    fun h => δ^(-((n:ℝ)+2*s))*gain 2 ((n:ℝ)+2*s) (δ⁻¹ • h) := by
  funext h
  rw [taperCost,gain,radial,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div,Real.rpow_two,← mul_assoc,
    ← Real.mul_rpow hd.le (by positivity),mul_div_cancel₀ _ hd.ne']

theorem taper_int [NeZero n] (hs : 0 < s) (hl : s < 1) (hd : 0 < δ) :
    Integrable (taperCost (n:=n) s δ) := by
  have hi : Integrable (gain 2 ((n:ℝ)+2*s)) (volume:Measure X) :=
    gain_int _ (by simp [Space];linarith) (by simp [Space];linarith)
  rw [dilate s hd]
  exact (hi.comp_smul (inv_ne_zero hd.ne')).const_mul _

theorem taper_value (n : ℕ) (s : ℝ) (hd : 0 < δ) :
    (∫ h : Space n, taperCost s δ h) = δ^(-(2*s)) * budget n s := by
  rw [dilate s hd,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg _ _ hd.le,
    smul_eq_mul,show Module.finrank ℝ (Space n) = n by simp [Space],← mul_assoc,← rpow_natCast,
    ← rpow_add hd,show -((n:ℝ)+2*s)+n = -(2*s) by ring]
  rfl

end NonLocalLib.Application.E8.Boundary

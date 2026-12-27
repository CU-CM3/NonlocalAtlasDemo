module

public import NonLocalLib.Application.E8BoundaryCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mollification acts on the first coordinate of the difference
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

open C10.Average

def moll (k : ℕ) (u : X → ℝ) := mean (movePoint n) (law n k) u

theorem jump_moll (hu : Whole s u) (k : ℕ) :
    jump s (moll k u) = mean (moveBase n) (law n k) (jump s u) := by
  have hi := pointwise (hu.field.locallyIntegrable (by norm_num)) k
  funext z
  obtain ⟨x,h⟩ := z
  change ((∫ t, u (x+h-t) ∂law n k) - (∫ t, u (x-t) ∂law n k))*weight s h =
    ∫ t, (u (x-t+h)-u (x-t))*weight s h ∂law n k
  rw [← integral_sub (hi (x+h)) (hi x),← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun t => by dsimp only;rw [show x+h-t=x-t+h by abel])

theorem moll_smooth (hu : Whole s u) (k : ℕ) : ContDiff ℝ ∞ (moll k u) :=
  smooth (hu.field.locallyIntegrable (by norm_num)) k

theorem Whole.mollify (hu : Whole s u) (k : ℕ) : Whole s (moll k u) := by
  refine ⟨(moll_smooth hu k).continuous.measurable,
    meanMemLp (movePoint n) (law n k) (by norm_num) (by norm_num) hu.field,?_⟩
  rw [jump_moll hu]
  exact meanMemLp (moveBase n) (law n k) (by norm_num) (by norm_num) hu.diff

theorem moll_limit (hu : Whole s u) :
    Tendsto (fun k => energy s (u-moll k u)) atTop (𝓝 0) := by
  have ha := meanConverges (movePoint n) (by norm_num) (by norm_num) hu.field
  have hb := meanConverges (moveBase n) (by norm_num) (by norm_num) hu.diff
  have h (a b : ℝ) : ‖a-b‖ ^ (2:ℝ) = (b-a)^2 := by
    rw [Real.norm_eq_abs,abs_sub_comm,Real.rpow_two,sq_abs]
  simpa only [energy,sq,jump_sub,jump_moll hu,Pi.sub_apply,
    ENNReal.toReal_ofNat,h,zero_add] using! ha.add hb

end NonLocalLib.Application.E8.Boundary

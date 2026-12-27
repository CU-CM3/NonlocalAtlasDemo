module

public import NonLocalLib.Application.E8BoundaryAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical separation over a Lipschitz boundary chart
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

/-- Coordinate-free Lipschitz graph condition. Heights along the
unit normal v are Lipschitz in the orthogonal projections. -/
structure Patch (S : Set X) (v : X) (L : ℝ) : Prop where
  unit : ‖v‖ = 1
  slope : 0 ≤ L
  graph : ∀ x ∈ S, ∀ y ∈ S, |⟪x-y,v⟫| ≤ L * ‖(x-y)-⟪x-y,v⟫ • v‖

/-- Each boundary point has a neighborhood where the boundary
lies on a Lipschitz graph. No single normal is required globally. -/
def LocalGraphs (S : Set X) :=
  ∀ x ∈ S, ∃ (U : Set X) (v : X) (L : ℝ), IsOpen U ∧ x ∈ U ∧ Patch (S ∩ U) v L

theorem Patch.height (hp : Patch S v L) (hx : x ∈ S) (hy : y ∈ S) (t : ℝ) :
    |t| ≤ (1+2*L)*‖(x-y)-t • v‖ := by
  let a := ⟪x-y,v⟫
  have h : |a-t| ≤ ‖(x-y)-t • v‖ := by
    have hi := abs_real_inner_le_norm ((x-y)-t • v) v
    rwa [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hp.unit,
      one_pow,mul_one,mul_one] at hi
  have he : (x-y)-a • v = (x-y-t • v) - (a-t) • v := by
    rw [sub_smul]
    abel
  have hj := norm_sub_le (x-y-t • v) ((a-t) • v)
  rw [← he,norm_smul,hp.unit,mul_one,Real.norm_eq_abs] at hj
  have hh : |a| ≤ L * (2*‖x-y-t • v‖) :=
    (hp.graph x hx y hy).trans (mul_le_mul_of_nonneg_left (by linarith only [h,hj]) hp.slope)
  have ha := abs_sub a (a-t)
  rw [sub_sub_cancel] at ha
  linarith

def spacing (L δ : ℝ) := (1+2*L) * (2*δ)

theorem Patch.close (hp : Patch S v L) (hx : x ∈ thickening δ S)
    (hy : x + t • v ∈ thickening δ S) : |t| < spacing L δ := by
  obtain ⟨b,hb,h₁⟩ := mem_thickening_iff.mp hx
  obtain ⟨a,ha,h₂⟩ := mem_thickening_iff.mp hy
  have hL := hp.slope
  refine (hp.height ha hb t).trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
  rw [show a-b-t • v = (a-(x+t • v))+(x-b) by abel]
  rw [dist_comm,dist_eq_norm] at h₂
  rw [dist_eq_norm] at h₁
  exact (norm_add_le _ _).trans_lt (by linarith)

end NonLocalLib.Application.E8.Boundary

module

public import NonLocalLib.Application.G8DebiasStatement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# G8 · normalization at a moving distance from the label
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

def power (o : Vec d) (r β : ℝ) (y : Vec d) := (dist y o/r)^β

def axis (o x : Vec d) (r : ℝ) := r⁻¹ • (x-o)

theorem unit (hx : dist x o = r) (hr : 0 < r) : ‖axis o x r‖ = 1 := by
  rw [axis,norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,hx,
    inv_mul_cancel₀ hr.ne']

theorem expand (hx : dist x o = r) (hr : 0 < r) (hh : 0 < h) (y : Vec d) (β : ℝ) :
    let a := axis o x r
    let z := Debias.delta h x y
    let s := h/r
    power o r β y = (1 + (2*⟪a,z⟫*s + ‖z‖^2*s^2))^(β/2) := by
  intro a z s
  have he : r⁻¹ • (y-o) = a+s • z := by
    dsimp [a,z,s,axis,Debias.delta]
    rw [smul_smul,show h/r*h⁻¹ = r⁻¹ by field_simp,← smul_add]
    abel_nf
  have hp : dist y o/r = ‖a+s • z‖ := by
    rw [← he,norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,div_eq_inv_mul]
  rw [power,hp,show β = (↑(2:ℕ):ℝ)*(β/2) by norm_num; ring,
    Real.rpow_natCast_mul (norm_nonneg _),norm_add_sq_real,show ‖a‖ = 1 from unit hx hr,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by unfold s; positivity)]
  norm_num
  ring_nf

theorem neighbor (hh : 0 < h) (hy : dist y x < 2*h) : ‖Debias.delta h x y‖ ≤ 2 := by
  rw [Debias.norm_delta hh]
  exact (div_le_iff₀ hh).mpr hy.le

end NonLocalLib.Application.G8.PowerBarrier

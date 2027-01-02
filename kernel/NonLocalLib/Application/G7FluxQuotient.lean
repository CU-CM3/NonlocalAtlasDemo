module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Kernel.PowerFluxWeighted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Bounds on the slope, curvature and the normalized difference
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

variable {d : ℕ} {p h β : ℝ} {u : Vec d → ℝ} {z : Vec d}

def diffq (h : ℝ) (u : Vec d → ℝ) (z : Vec d) := (u (h • z)-u 0) / h

theorem first_control (hu : Cubic u h β) (hz : ‖z‖ < 2) :
    |D u 0 z| ≤ 2*β := by
  rw [← Real.norm_eq_abs]
  exact ((D u 0).le_opNorm z).trans ((mul_le_mul hu.first hz.le (norm_nonneg z)
    hu.nonneg).trans (le_of_eq (mul_comm _ _)))

theorem curvature (hu : Cubic u h β) (hz : ‖z‖ < 2) :
    |H u 0 z z / 2| ≤ 2*β := by
  have hb := ((H u 0).le_opNorm z).trans (mul_le_mul hu.second hz.le (norm_nonneg z) hu.nonneg)
  have hc := ((H u 0 z).le_opNorm z).trans (mul_le_mul hb hz.le
    (norm_nonneg _) (mul_nonneg hu.nonneg (by norm_num)))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← Real.norm_eq_abs]
  linarith

theorem quotient (hh : 0 < h) (hu : Cubic u h β) (hz : ‖z‖ < 2) :
    |diffq h u z-D u 0 z-h*(H u 0 z z / 2)| ≤ 4*β*h^2 := by
  have he := third hh hu hz
  rw [← first,← second] at he
  rw [diffq,show (u (h • z)-u 0) / h-D u 0 z-h*(H u 0 z z / 2) =
    (u (h • z)-u 0-h*D u 0 z-h^2/2*H u 0 z z)/h by field_simp,
    abs_div,abs_of_pos hh,div_le_iff₀ hh]
  linarith

theorem scaling (p : ℝ) (hh : 0 < h) (u : Vec d → ℝ) (z : Vec d) :
    psi p (u 0-u (h • z)) = -(h^(p-1))*psi p (diffq h u z) := by
  rw [show u 0-u (h • z) = -(h*diffq h u z) by
    rw [diffq,mul_div_cancel₀ _ hh.ne',neg_sub],NonLocalLib.Kernel.PowerFlux.odd,psi,psi,abs_mul,abs_of_pos hh,
    Real.mul_rpow hh.le (abs_nonneg _),show h^(p-1) = h^(p-2)*h by
      rw [← Real.rpow_add_one hh.ne',show p-2+1=p-1 by ring]]
  ring

end NonLocalLib.Application.G7.Flux

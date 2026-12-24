module

public import NonLocalLib.Application.N15
public import NonLocalLib.Application.N15Boundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N15 · energy benchmark for the one-dimensional sine experiment

The nodal interpolant on every cell has slope within π²h of
the exact derivative. A near/far split at h gives the energy
exponent when the interpolation error has the resulting
short- and long-translation bounds.
-/

@[expose] public section
noncomputable section
open NonLocalLib.Kernel.Energy NonLocalLib.Application.N15.Boundary Set Real
namespace NonLocalLib.Application.N15.Sine

def wave (x : ℝ) := sin (π*x)
def velocity (x : ℝ) := π*cos (π*x)

theorem velocity_lip (x y : ℝ) : |velocity x - velocity y| ≤ π^2*|x-y| := by
  unfold velocity
  rw [←mul_sub,abs_mul,abs_of_pos pi_pos,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  simpa only [← mul_sub,abs_mul,abs_of_pos pi_pos] using abs_cos_sub_cos_le (π*x) (π*y)

theorem gradient (x : ℝ) : HasDerivAt wave (velocity x) x := by
  have h := ((hasDerivAt_id' x).const_mul π).sin
  unfold wave
  simpa only [mul_one,velocity,mul_comm] using h

-- claim: N15-result-7@1
/-- The exact interior data of (5.1) on a single mesh cell.
At every point of the closed cell the difference between the
exact derivative and the P1 interpolant slope is at most π²h.
Endpoint values match the zero exterior extension. -/
theorem cell (a b x : ℝ) (h : a < b) (hx : x ∈ Icc a b) :
    wave (-1) = 0 ∧ wave 1 = 0 ∧
    |velocity x - (wave b - wave a)/(b-a)| ≤ π^2*(b-a) := by
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope wave velocity h
    (continuous_iff_continuousAt.mpr (fun x => (gradient x).continuousAt)).continuousOn
    (fun y _ => gradient y)
  refine ⟨by simp [wave],by simp [wave],?_⟩
  rw [←eq]
  refine (velocity_lip x c).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact abs_le.mpr ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {u v : E} {s h C : ℝ}

-- claim: N15-result-7@1
/-- Derivation of the comparison exponent 2−s in Table 2.
Assume an energy majorant from the squared translation bounds
Ch²r² for short and Ch⁴ for long jumps of the interpolation
error. This gives the theoretical benchmark by Galerkin
optimality. It does not fit or assert the measured slopes. -/
theorem benchmark (g : Galerkin W u v) (hh : 0 < h) (hs : 1/2 < s)
    (hs' : s < 1) (hC : 0 ≤ C)
    (interp : ∃ z ∈ W, ‖u-z‖^2 ≤ C*(near h 2 (2-2*s) + far h 4 (2*s))) :
    ‖u-v‖ ≤ √(C*(1/(2-2*s)+1/(2*s))) * h^(2-s) := by
  obtain ⟨z,hz,b⟩ := interp
  have hp : 0 < 2-2*s := by linarith
  have hq : 0 < 2*s := by linarith
  rw [near_value hh hp,far_value hh hq,
    show 2+(2-2*s) = 4-2*s by ring] at b
  have w : (h^(2-s))^2 = h^(4-2*s) := by
    rw [sq,←Real.rpow_add hh]
    congr 1
    ring
  have p : 0 ≤ C*(1/(2-2*s)+1/(2*s)) := by positivity
  refine (g.best hz).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt p,w]
  exact b.trans_eq (by ring)

#print axioms cell
#print axioms benchmark
end NonLocalLib.Application.N15.Sine

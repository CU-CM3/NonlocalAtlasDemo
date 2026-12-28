module

public import NonLocalLib.Application.H4FifthCompare
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A Gaussian change of variables on the positive half-line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
variable {b a r x : ℝ}

namespace Fold

def phi (b x : ℝ) := x/2 - b/x

def psi (b x : ℝ) := 2*b/x

def G (b x : ℝ) := exp (-(phi b x)^2)

theorem onto (hb : 0 < b) : phi b '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro y
  have h : -y < √(y^2+2*b) := by
    have h' := Real.sqrt_lt_sqrt (sq_nonneg y) (lt_add_of_pos_right (y^2) (by positivity : 0 < 2*b))
    rw [Real.sqrt_sq_eq_abs] at h'
    exact (neg_le_abs _).trans_lt h'
  have hp : 0 < y+√(y^2+2*b) := by linarith
  refine ⟨_,hp,?_⟩
  rw [phi]
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y^2+2*b)]

theorem mono (hb : 0 < b) : StrictMonoOn (phi b) (Ioi 0) := by
  intro x hx y _ h
  have he := div_le_div_of_nonneg_left hb.le hx h.le
  unfold phi
  linarith

theorem deriv_phi (hx : 0 < x) :
    HasDerivWithinAt (phi b) (1/2+b/x^2) (Ioi 0) x := by
  have hd := ((hasDerivAt_id' x).div_const 2).sub
    ((hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne')
  rw [show 1/2+b/x^2 = 1/2-(0*x-b*1)/x^2 by ring]
  exact hd.hasDerivWithinAt

theorem recur (hb : 0 < b) : psi b '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact div_pos (by positivity) hy
  intro hx
  have hp : 0 < x := hx
  refine ⟨_,div_pos (by positivity : 0 < 2*b) hp,?_⟩
  unfold psi
  field_simp

theorem anti (hb : 0 < b) : StrictAntiOn (psi b) (Ioi 0) := by
  intro x hx y _ h
  exact div_lt_div_of_pos_left (by positivity) hx h

theorem deriv_psi (hx : 0 < x) :
    HasDerivWithinAt (psi b) (-(2*b/x^2)) (Ioi 0) x := by
  have hd := (hasDerivAt_const x (2*b)).div (hasDerivAt_id' x) hx.ne'
  rw [show -(2*b/x^2) = (0*x-2*b*1)/x^2 by ring]
  exact hd.hasDerivWithinAt

theorem symmetry (hb : 0 < b) (hx : 0 < x) : G b (psi b x) = G b x := by
  have he : phi b (psi b x) = -phi b x := by
    unfold psi phi
    field_simp
    ring
  rw [G,G,he,neg_sq]

#print axioms symmetry

end Fold

end NonLocalLib.Application.H4.Fifth

module

public import NonLocalLib.Application.P2StateWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — expanding the scalar energy on the entire vector state space

Write I for the integral of the weighted current length and m for the
weighted reference volume. The isotropic projection coefficient is I/m.
This identity turns (104) into a polynomial in I plus a weighted square.
The special case with zero shear coefficient is (100).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} (a : Radial δ w M) (Y : State δ)

theorem deviator_projection (x : Vec3) :
    deviation δ w Y x = ‖Y x‖ - weightedLength a Y / mass δ w * ‖x‖ := by
  have hm := a.influence.pos
  rw [deviation,(extension_formula a Y).2]
  field_simp
  ring

theorem deviator_expansion :
    (fun x => w ‖x‖ * deviation δ w Y x ^ 2) = fun x =>
      w ‖x‖ * ‖Y x‖ ^ 2 -
        (2 * (weightedLength a Y / mass δ w)) * integrand w Y x +
        (weightedLength a Y / mass δ w)^2 * (w ‖x‖ * ‖x‖^2) := by
  funext x
  rw [deviator_projection a Y x,integrand]
  ring

include a in
theorem admissible : Solid.Admissible δ w Y := by
  refine ⟨(extension_formula a Y).1,?_⟩
  rw [deviator_expansion a Y]
  exact ((a.coefficient.finite Y).sub ((integrand_finite a Y).const_mul _)).add
    (a.influence.finite.const_mul _)

theorem deviator_moment :
    (∫ x, w ‖x‖ * deviation δ w Y x ^ 2 ∂bonds δ) =
      2 * WeightedSquare.halfSquare (fun x => w ‖x‖) Y -
      weightedLength a Y ^ 2 / mass δ w := by
  have hi := (integrand_finite a Y).const_mul (2 * (weightedLength a Y / mass δ w))
  have hj := a.influence.finite.const_mul ((weightedLength a Y / mass δ w)^2)
  have hm := a.influence.pos
  rw [deviator_expansion a Y,integral_add ((a.coefficient.finite Y).sub' hi) hj,
    integral_sub (a.coefficient.finite Y) hi,integral_const_mul,integral_const_mul,
    ← weightedLength_eq a Y,WeightedSquare.halfSquare]
  change _ - _ + _ * mass δ w = _
  field_simp
  ring

def potential (δ k α : ℝ) (w : ℝ → ℝ) (Y : State δ) := energy δ k α w Y

theorem potential_formula (k α : ℝ) :
    potential δ k α w Y =
      k/2 * (3/mass δ w * (weightedLength a Y - mass δ w))^2 +
      α * WeightedSquare.halfSquare (fun x => w ‖x‖) Y -
      (α/(2*mass δ w)) * (weightedLength a Y)^2 := by
  rw [potential,P2Isotropy.energy,(extension_formula a Y).2,deviator_moment a Y]
  have hm := a.influence.pos
  field_simp
  ring

#print axioms admissible
#print axioms potential_formula

end NonLocalLib.Application.P2.Constitutive

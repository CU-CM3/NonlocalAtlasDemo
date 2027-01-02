module

public import NonLocalLib.Application.P2SimpleLaw
public import NonLocalLib.Application.P2OrdinaryEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — embedding the force in the ordinary material framework

For the same weight, potential and coefficients, identify the scalar
intensity as an L² state. This gives the hypothesis of the earlier
length-factorization theorem, including its scalar derivative.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} (a : Radial δ w M) (Y : State δ)

open Ordinary

def scalar (k α : ℝ) (U : State δ) : S (bonds δ) :=
  multiplier a U k α • a.weight + α • a.coefficient.gradient (lengths U)

theorem scalar_ae (k α : ℝ) : scalar a k α Y =ᵐ[bonds δ] intensity δ k α w Y := by
  let c := multiplier a Y k α
  let u := a.coefficient.gradient (lengths Y)
  filter_upwards [Lp.coeFn_add (c • a.weight) (α • u),Lp.coeFn_smul c a.weight,
    Lp.coeFn_smul α u,a.coefficient.gradient_ae (lengths Y),a.weight_ae,lengths_ae Y]
    with x hx hy hz hu hw hl
  change (c • a.weight + α • u : S (bonds δ)) x = _
  rw [hx,Pi.add_apply,hy,hz,Pi.smul_apply,Pi.smul_apply]
  unfold u
  rw [hu,hw,hl,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  unfold c multiplier intensity
  rw [deviator_projection a Y x]
  ring

theorem ordinary_law (k α : ℝ) : Law (potential δ k α w) (scalar a k α) := by
  intro U h
  have he : (Direction.dir U h).embed (scalar a k α U) = stateForce a U k α := by
    apply Lp.ext
    filter_upwards [(Direction.dir U h).embed_ae (scalar a k α U),scalar_ae a U k α,
      stateForce_ae a U k α] with x hx hy hz
    rw [hx,hy,hz]
    rfl
  rw [he]
  exact state_derivative a U h k α

theorem scalar_derivative (hy : free Y) (k α : ℝ) :
    HasFDerivAt (scalarEnergy (potential δ k α w)) (innerSL ℝ (scalar a k α Y)) (lengths Y) :=
  (ordinary_law a k α).scalar_deriv Y hy

#print axioms scalar_ae
#print axioms ordinary_law
#print axioms scalar_derivative

end NonLocalLib.Application.P2.Constitutive

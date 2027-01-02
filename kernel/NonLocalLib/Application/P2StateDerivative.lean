module

public import NonLocalLib.Application.P2StateEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — full derivative in the vector state norm

This calculation starts with the potential on vector states. It does
not differentiate the length map as a map from L² to L². The derivative
of the scalar weighted integral suffices for both materials.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} (a : Radial δ w M) (Y : State δ)

def multiplier (k α : ℝ) :=
  3*k/mass δ w * dilation δ w Y - α * weightedLength a Y / mass δ w

def stateForce (k α : ℝ) : State δ :=
  multiplier a Y k α • WeightedDirection.vector a.weight Y +
    α • a.coefficient.gradient Y

theorem state_derivative (hy : Ordinary.free Y) (k α : ℝ) :
    HasFDerivAt (potential δ k α w) (innerSL ℝ (stateForce a Y k α)) Y := by
  have hd := length_derivative a Y hy
  have ht := (hd.sub_const (mass δ w)).const_mul (3/mass δ w)
  have h₁ := (ht.pow 2).const_mul (k/2)
  have h₂ := (a.coefficient.derivative Y).const_mul α
  have h₃ := (hd.pow 2).const_mul (α/(2*mass δ w))
  have hf := (h₁.add h₂).sub h₃
  convert hf using 1
  · exact funext fun U => potential_formula a U k α
  apply ContinuousLinearMap.ext
  intro z
  simp [stateForce,nsmul_eq_mul,
    multiplier,(extension_formula a Y).2]
  have hm := a.influence.pos
  field_simp
  ring

theorem direction_mul (v : Vec3) : ‖v‖ • WeightedDirection.unit v = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [WeightedDirection.unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]

theorem stateForce_ae (k α : ℝ) : stateForce a Y k α =ᵐ[bonds δ] force δ k α w Y := by
  let c := multiplier a Y k α
  let v := WeightedDirection.vector a.weight Y
  let u := a.coefficient.gradient Y
  filter_upwards [Lp.coeFn_add (c • v) (α • u),Lp.coeFn_smul c v,Lp.coeFn_smul α u,
    WeightedDirection.vector_ae a.weight Y,a.coefficient.gradient_ae Y,a.weight_ae]
    with x hx hy hz hv hu hw
  change ((c • v + α • u : State δ) x) = _
  rw [hx,Pi.add_apply,hy,hz,Pi.smul_apply,Pi.smul_apply]
  unfold v u
  rw [hv,hu,hw]
  conv_lhs =>
    rhs
    rhs
    rhs
    rw [← direction_mul (Y x)]
  simp only [smul_smul,← add_smul]
  change _ • WeightedDirection.unit (Y x) = intensity δ k α w Y x • WeightedDirection.unit (Y x)
  congr 1
  unfold c multiplier intensity
  rw [deviator_projection a Y x]
  ring

include a in
theorem force_mem (k α : ℝ) : MemLp (force δ k α w Y) 2 (bonds δ) :=
  (Lp.memLp _).ae_eq (stateForce_ae a Y k α)

#print axioms state_derivative
#print axioms stateForce_ae
#print axioms force_mem

end NonLocalLib.Application.P2.Constitutive

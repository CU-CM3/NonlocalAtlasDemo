module

public import NonLocalLib.Application.P2OrdinaryStates
public import NonLocalLib.Application.P2SolidRadial
public import NonLocalLib.Application.P2StateExamples
public import NonLocalLib.Kernel.WeightedSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — admissible vector states on the spherical horizon

The state norm is (13). A bounded influence with positive weighted
volume produces a linear weight in L². Dilation and all the scalar
integrals are thus defined on every vector L² class.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

abbrev State (δ : ℝ) := Ordinary.V (bonds δ)

structure Radial (δ : ℝ) (w : ℝ → ℝ) (M : ℝ) : Prop where
  influence : Solid.Influence δ w
  coefficient : WeightedSquare.Weight (bonds δ) (fun x => w ‖x‖) M

variable {δ M k α : ℝ} {w : ℝ → ℝ} (a : Radial δ w M) (Y : State δ)

include a in
theorem Radial.weight_mem : MemLp (fun x : Vec3 => w ‖x‖ * ‖x‖) 2 (bonds δ) := by
  have hm : AEStronglyMeasurable (fun x : Vec3 => w ‖x‖ * ‖x‖) (bonds δ) :=
    a.coefficient.measurable.mul
      (show Measurable (fun x : Vec3 => ‖x‖) from measurable_id.norm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  apply (a.influence.finite.const_mul M).mono' (hm.pow 2)
  filter_upwards [a.coefficient.bound] with x hx
  change ‖(w ‖x‖ * ‖x‖)^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx.2 hx.1) (sq_nonneg _)

def Radial.weight : Lp ℝ 2 (bonds δ) := a.weight_mem.toLp _

theorem Radial.weight_ae : a.weight =ᵐ[bonds δ] fun x => w ‖x‖ * ‖x‖ :=
  a.weight_mem.coeFn_toLp

theorem Radial.weight_nonneg : ∀ᵐ x ∂bonds δ, 0 ≤ a.weight x := by
  filter_upwards [a.weight_ae,a.influence.nonneg] with x hx hy
  rw [hx]
  exact mul_nonneg hy (norm_nonneg _)

def weightedLength := WeightedDirection.total a.weight Y

def integrand (w : ℝ → ℝ) (Y : Vec3 → Vec3) (x : Vec3) := w ‖x‖ * ‖x‖ * ‖Y x‖

theorem total_ae :
    (fun x => a.weight x * ‖Y x‖) =ᵐ[bonds δ] integrand w Y := by
  filter_upwards [a.weight_ae] with x hx
  rw [integrand,hx]

include a in
theorem integrand_finite : Integrable (integrand w Y) (bonds δ) :=
  (WeightedDirection.finite a.weight Y).congr (total_ae a Y)

theorem weightedLength_eq : weightedLength a Y = ∫ x, integrand w Y x ∂bonds δ :=
  integral_congr_ae (total_ae a Y)

theorem extension_formula :
    Integrable (contribution w Y) (bonds δ) ∧
    dilation δ w Y = 3 / mass δ w * (weightedLength a Y - mass δ w) := by
  have e : contribution w Y = fun x => integrand w Y x - w ‖x‖ * ‖x‖^2 := by
    funext x
    unfold contribution integrand
    ring
  rw [dilation,e,weightedLength_eq,integral_sub (integrand_finite a Y) a.influence.finite]
  exact ⟨(integrand_finite a Y).sub a.influence.finite,rfl⟩

theorem length_derivative (hy : Ordinary.free Y) :
    HasFDerivAt (weightedLength a) (innerSL ℝ (WeightedDirection.vector a.weight Y)) Y :=
  WeightedDirection.total_derivative a.weight Y a.weight_nonneg hy

#print axioms Radial.weight_mem
#print axioms extension_formula
#print axioms length_derivative

end NonLocalLib.Application.P2.Constitutive

module

public import NonLocalLib.Application.H4FifthPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Scalar reconstruction of a variable-coefficient Dirichlet solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b z : ℝ} {ρ u v p : ℝ → ℝ} {y : ℝ → E}

/-- On (a,b), ρ is the reciprocal of the scalar diffusion coefficient,
p the flux, u the state, and v the divergence of the flux. -/
structure System (a b : ℝ) (ρ u v p : ℝ → ℝ) : Prop where
  state : Continuous u
  source : Continuous v
  flux : Continuous p
  left : u a = 0
  right : u b = 0
  first : ∀ z ∈ Ioo a b, HasDerivAt u (ρ z * p z) z
  second : ∀ z ∈ Ioo a b, HasDerivAt p (v z) z

namespace System

variable (H : System a b ρ u v p)
include H

theorem scale (c : ℝ) : System a b ρ (fun z => c*u z) (fun z => c*v z) (fun z => c*p z) := by
  refine ⟨continuous_const.mul H.state,continuous_const.mul H.source,
    continuous_const.mul H.flux,by rw [H.left,mul_zero],by rw [H.right,mul_zero],
    fun z hz => ?_,fun z hz => (H.second z hz).const_mul c⟩
  rw [mul_left_comm]
  exact (H.first z hz).const_mul c

theorem primitive (hz : z ∈ Icc a b) :
    advance a v z = p z - p a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 H.flux.continuousOn
    (fun r hr => H.second r ⟨hr.1,hr.2.trans_le hz.2⟩) (H.source.intervalIntegrable _ _)

theorem origin (hρ : Continuous ρ) (hz : z ∈ Icc a b) :
    (∫ r in a..z, ρ r * p r) = u z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 H.state.continuousOn
    (f':=fun r => ρ r*p r) (fun r hr => H.first r ⟨hr.1,hr.2.trans_le hz.2⟩)
    ((hρ.mul H.flux).intervalIntegrable _ _)
  rwa [H.left,sub_zero] at h

theorem shift_eq (hab : a < b) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z) :
    shift a b ρ v = -p a := by
  have he : (∫ r in a..b, ρ r • advance a v r) =
      ∫ r in a..b, ρ r * p r - ρ r * p a := by
    rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro r hr
    dsimp only
    rw [smul_eq_mul,H.primitive (Ioc_subset_Icc_self hr),mul_sub]
  have hi : IntervalIntegrable (fun r => ρ r * p r) volume a b :=
    (hρ.mul H.flux).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun r => ρ r * p a) volume a b :=
    (hρ.mul continuous_const).intervalIntegrable _ _
  rw [shift,he,intervalIntegral.integral_sub hi hc,H.origin hρ (right_mem_Icc.mpr hab.le),
    H.right,zero_sub,intervalIntegral.integral_mul_const,smul_eq_mul,mul_neg,
    inv_mul_cancel_left₀ (positive hab hρ hp).ne']

theorem reconstruct (hab : a < b) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)
    (hz : z ∈ Icc a b) : u z = potential a b ρ v z := by
  rw [← H.origin hρ hz,potential,advance,intervalIntegral.integral_of_le hz.1,
    intervalIntegral.integral_of_le hz.1]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  dsimp only
  rw [smul_eq_mul,Interval.flux,H.primitive ⟨hr.1.le,hr.2.trans hz.2⟩,H.shift_eq hab hρ hp]
  ring

#print axioms reconstruct

end System
end Interval

end NonLocalLib.Application.H4.Fifth

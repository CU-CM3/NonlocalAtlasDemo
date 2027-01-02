module

public import NonLocalLib.Application.A7BallDensity
public import NonLocalLib.Application.A7BallEquality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The variational quotient on the physical, normalized kernel
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

def rate (a c : ℝ) := c * V * minimum a

theorem Realizes.degree_eq (hJ : Realizes a c J) {x} (hx : x ∈ Ω) :
    degree J Ω x = rate a c + c*V*D a x := by
  have he := Threshold.inside.mono (fun y hy => hJ.inside x hx y hy)
  rw [degree,integral_congr_ae he,integral_const_mul,row_integral,rate]
  ring

theorem Realizes.gain_eq (hJ : Realizes a c J) (u : State) {x} (hx : x ∈ Ω) :
    gain J Ω u x = c * K a (⇑u) x := by
  rw [gain,K,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Threshold.inside] with y hy
  rw [hJ.inside x hx y hy,mul_assoc]

theorem Realizes.shifted (hJ : Realizes a c J)
    {k : Jump.Rate Space} (hk : ∀ x ∈ Ω, ∀ y ∈ Ω, k.k x y = J (x-y))
    {A : State →L[ℝ] State} (ha : Acts k (degree J Ω) A) (u : State) :
    ⟪u,shift A (rate a c) u⟫ = c * excessForm a (⇑u) (⇑u) := by
  rw [L2.inner_def,defect_form a (Lp.memLp u) (Lp.memLp u),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Threshold.inside,ha.shifted (rate a c) u] with x hx hy
  have he : spread k u x = gain J Ω u x := by
    apply integral_congr_ae
    filter_upwards [Threshold.inside] with y hz
    rw [hk x hx y hz]
  rw [Real.inner_apply,hy,he,hJ.gain_eq _ hx,hJ.degree_eq hx,defect]
  ring

def singular (ha : Tuned a) : State := ha.vector.toLp _

theorem Tuned.singular_mean (ha : Tuned a) : zeroAverage (singular ha) := by
  rw [zeroAverage,show (∫ x, singular ha x ∂μ) = _ from integral_congr_ae ha.vector.coeFn_toLp]
  exact ha.mean

theorem Tuned.singular_ne (ha : Tuned a) : singular ha ≠ 0 := by
  intro he
  have hv : ⇑(singular ha) =ᵐ[μ] ψ a := ha.vector.coeFn_toLp
  rw [he] at hv
  have h₀ : (∫ x, q x*ψ a x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hv,Lp.coeFn_zero ℝ 2 μ] with x hx hy
    rw [← hx,hy,Pi.zero_apply,mul_zero]
  rw [ha.coefficient] at h₀
  have := vol_pos
  exact (by positivity : 0 < 5*V/14).ne' h₀

end NonLocalLib.Application.A7.Threshold

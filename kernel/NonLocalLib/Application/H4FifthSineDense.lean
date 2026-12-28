module

public import NonLocalLib.Application.H4FifthSineAlgebra
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Orthogonality to the sine family kills the weighted L² function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem weighted (g : Lp ℝ 2 ν) :
    ∃ v : Lp ℝ 2 ν, ∀ᵐ z ∂ν, v z = g z * mode M 0 z := by
  have hm : MemLp (fun z => g z * mode M 0 z) 2 ν := by
    apply ((Lp.memLp g).norm.const_mul ‖mode M 0‖).mono'
      ((Lp.memLp g).aestronglyMeasurable.mul (mode M 0).continuous.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((mode M 0).norm_coe_le_norm z) (norm_nonneg _)
  exact ⟨_,hm.coeFn_toLp⟩

theorem multiply_inner {g v : Lp ℝ 2 ν}
    (hv : ∀ᵐ z ∂ν, v z = g z * mode M 0 z) (f : C(Icc 0 M,ℝ)) :
    ⟪v,embed ν f⟫ = ⟪g,embed ν (f * mode M 0)⟫ := by
  rw [embed,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν f,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν (f*mode M 0),hv] with z hf hh hg
  rw [hf,hh,hg,Real.inner_apply,Real.inner_apply,mul_apply]
  ring

theorem test_packet {g : Lp ℝ 2 ν}
    (hg : ∀ n, ⟪g,family ν n⟫ = 0) (hM : 0 < M) (f : C(Icc 0 M,ℝ)) :
    ⟪g,embed ν (f * mode M 0)⟫ = 0 := by
  let L := (innerSL ℝ g).comp (embed ν)
  have h₀ : packet M ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n,rfl⟩
    exact hg n
  have hc : IsClosed (LinearMap.ker L.toLinearMap : Set C(Icc 0 M,ℝ)) := L.isClosed_ker
  exact closure_minimal (s := (packet M : Set C(Icc 0 M,ℝ)))
    (fun _ hz => h₀ hz) hc (packet_closure hM f)

theorem l2_zero {v : Lp ℝ 2 ν} (hv : ∀ f : C(Icc 0 M,ℝ), ⟪v,embed ν f⟫ = 0) :
    v = 0 := by
  have hd : DenseRange (embed ν) := ContinuousMap.toLp_denseRange ℝ ν ℝ (by simp)
  have hs : IsClosed {x : Lp ℝ 2 ν | ⟪v,x⟫ = 0} :=
    isClosed_eq (innerSL ℝ v).continuous continuous_const
  have hh : range (embed ν) ⊆ {x : Lp ℝ 2 ν | ⟪v,x⟫ = 0} := by
    rintro _ ⟨f,rfl⟩
    exact hv f
  exact inner_self_eq_zero.mp (closure_minimal hh hs (hd v))

#print axioms weighted
#print axioms l2_zero
#print axioms test_packet

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth

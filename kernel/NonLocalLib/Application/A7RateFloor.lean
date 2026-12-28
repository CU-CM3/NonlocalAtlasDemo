module

public import NonLocalLib.Application.A7GapTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A7 · Loss bound on the physical domain

Interior balls shrink to the chosen point. Only continuity on
the open set and the finite-volume restriction are used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7.Sixth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open Jump.Square Real

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {U : Set X} {J : X → ℝ}

open Metric

theorem rate_floor (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (hn : ∀ x, 0 ≤ J x) (he : ∀ z, J (-z) = J z) :
    letI := finite_volume hb
    ∀ x ∈ U, beta (volume.restrict U) (fun x y => J (x-y)) ≤ ∫ y in U, J (x-y) := by
  let _ := finite_volume hb
  intro x hx
  obtain ⟨k,hk,hs⟩ := restricted_rate hU hb hJ he
  have hi : ∀ᵐ z ∂volume.restrict U, z ∈ U := ae_restrict_mem hU.measurableSet
  have h1 : ∀ᵐ z ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U, 0 ≤ k.k z y := by
    filter_upwards [hi] with z hz
    filter_upwards [hi] with y hy
    rw [hk z hz y hy]
    exact hn _
  have hm : (volume.restrict U).real univ ≠ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (hU.measure_pos volume ⟨x,hx⟩).ne'
      (isFiniteMeasure_restrict.mp (finite_volume hb))).ne'
  have hp (r : ℝ) (hr : 0 < r) : 0 < (volume.restrict U) (ball x r) := by
    rw [Measure.restrict_apply measurableSet_ball]
    exact (isOpen_ball.inter hU).measure_pos _ ⟨x,mem_ball_self hr,hx⟩
  have hc : ∀ᵐ y ∂volume.restrict U, ContinuousAt (fun u => k.k u y) x := by
    filter_upwards [hi] with y hy
    have h : Continuous (fun u => J (u-y)) := hJ.comp (continuous_id'.sub continuous_const)
    apply h.continuousAt.congr
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (hk z hz y hy).symm
  rw [← same_gap hU k hk]
  refine (local_bound k hs h1 hm x hp hc).trans_eq ?_
  exact integral_congr_ae (hi.mono fun y hy => hk x hx y hy)

#print axioms rate_floor

end NonLocalLib.Application.A7.Sixth

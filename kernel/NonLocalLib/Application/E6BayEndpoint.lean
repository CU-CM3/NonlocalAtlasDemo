module

public import NonLocalLib.Application.E6BayGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal dissipation at arbitrary positive endpoints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

theorem after_cost [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : Scheme T hm c J Z) (hU : Limit J U)
    (hp : T P = state hm f) (hs : 0 < s) (hg : Optimal T (state hm (U s f)) G) :
    distance ν m (U s f).val f.val ≤ (s:ℝ)*c*constant m*(‖P‖^2-‖G‖^2) := by
  let u := fun n => (J (width s n))^[n+1] f
  let v := U s f
  choose F hF hle hd using fun n => cost_on_grid S (width_pos hs n) hp n
  obtain ⟨p,B,i,hp',hb,_,hi,he⟩ := grid_limit S hU hs hF hle
  have hid := hp'.unique hg
  subst p
  have hu : Tendsto (fun n => (u (i n)).val) atTop (𝓝 v.val) :=
    (hU.endpt s hs f).comp hi.tendsto_atTop
  obtain ⟨j,hj,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hC : ∀ᵐ x ∂ν, Tendsto (fun n => cost m (u (i (j n))).val f.val x)
      atTop (𝓝 (cost m v.val f.val x)) := by
    filter_upwards [hlim] with x hx
    exact ((((pcontinuous (midpoint_pos hm)).tendsto _).comp hx).sub_const _).pow _
  have hK (n : ℕ) : distance ν m (u (i (j n))).val f.val ≤
      (s:ℝ)*c*constant m*(‖P‖^2-‖F (i (j n))‖^2) := by
    have h := hd (i (j n))
    rw [E6EulerGrid.exact_time] at h
    exact h
  have hD : Tendsto (fun n => (s:ℝ)*c*constant m*(‖P‖^2-‖F (i (j n))‖^2))
      atTop (𝓝 ((s:ℝ)*c*constant m*(‖P‖^2-B))) :=
    ((he.comp hj.tendsto_atTop).const_sub _).const_mul _
  have hM : Measurable (cost m v.val f.val) :=
    ((zed_meas hm _).sub (zed_meas hm _)).pow_const (2:ℕ)
  have hl := bounded_ae (fun n => cost_int hm (u (i (j n))) f)
    (fun _ _ => sq_nonneg _) hK hD hM hC
  exact hl.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _)
    (mul_nonneg (mul_nonneg s.coe_nonneg S.positive.le) (constant_pos m).le))

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet

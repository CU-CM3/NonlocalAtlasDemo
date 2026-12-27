module

public import NonLocalLib.Application.E6ChamberFreeze
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The joint parabolic limit at any moving observation time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6StepMoment E6EulerGrid E6EulerConvergence E6EulerContinuity
open NonLocalLib.Kernel ContractiveExtension
open E6Continue.Spectral.Variation (err err_limit err_small)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : Resolver ν}
    {T : Flow (bounded ν)} {r a : ℝ} {τ : ℝ≥0}

variable {R : ℕ → Resolver ν} {F : ℕ → Flow (bounded ν)}
    {t : ℝ≥0} {τs : ℕ → ℝ≥0} {f : Lp ℝ 1 ν}

structure Converging (J : Resolver ν) (R : ℕ → Resolver ν)
    (T : Flow (bounded ν)) (F : ℕ → Flow (bounded ν)) : Prop where
  approx : Approx J
  compare : ∀ n, Compare (R n)
  limit : Limit J T.run
  limits : ∀ n, Limit (R n) (F n).run
  steps : ∀ r > (0:ℝ), ∀ u, Tendsto (fun n => (R n r u).val) atTop (𝓝 (J r u).val)

namespace Converging

theorem iterates (a : Converging J R T F) (hr : 0 < r)
    (u : bounded ν) (i : ℕ) :
    Tendsto (fun n => ((R n r)^[i] u).val) atTop (𝓝 ((J r)^[i] u).val) := by
  induction i with
  | zero => exact tendsto_const_nhds
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    apply E6EulerContinuity.near (a.steps _ hr ((J r)^[i] u))
    rw [tendsto_iff_dist_tendsto_zero] at ih
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (a.compare n).close hr
        ((R n r)^[i] u) ((J r)^[i] u) 1) ih

theorem run (a : Converging J R T F)
    (ht : Tendsto τs atTop (𝓝 t)) (u : bounded ν) :
    Tendsto (fun n => ((F n).run (τs n) u).val) atTop (𝓝 (T.run t u).val) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := a.approx u _ (by positivity : 0 < ε/8)
  let D := dist (J r u).val u.val
  obtain ⟨δ,hδ,hδ'⟩ := err_small (show 2*D < ε/2 by unfold D; linarith only [hr',hε]) t r
  have hU := a.limit
  obtain ⟨b,i,hb,hb',hi,hui⟩ := hU.sample t u (lt_min hδ (by positivity : 0 < ε/4))
  have hd := (a.steps _ hr u).dist (tendsto_const_nhds (x := u.val))
  have hsmall := (err_limit ht hd b r).eventually
    (gt_mem_nhds (hδ' b hb (lt_of_lt_of_le hb' (min_le_left _ _))))
  have hgrid := Metric.tendsto_nhds.mp (a.iterates hb u i) (ε/4) (by positivity)
  filter_upwards [hsmall,hgrid] with n hn hn'
  have h₁ := (grid_bound (a.compare n) (a.limits n) hr hb u hi (τs n)).trans_lt hn
  have h₂ := (dist_comm _ _).trans_lt (hui.trans_le (min_le_right _ _))
  apply (dist_triangle _ ((R n b)^[i] u).val _).trans_lt
  apply (add_le_add h₁.le (dist_triangle _ ((J b)^[i] u).val _)).trans_lt
  linarith only [hn',h₂]

theorem evolve (a : Converging J R T F)
    (ht : Tendsto τs atTop (𝓝 t)) {fs : ℕ → Lp ℝ 1 ν} (hf : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => (F n).evolve (τs n) (fs n)) atTop (𝓝 (T.evolve t f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨u,hu⟩ := T.denseRange.exists_dist_lt f hq
  change dist f u.val < ε/4 at hu
  have hrun := a.run ht u
  simp only [← Flow.agree] at hrun
  filter_upwards [Metric.tendsto_nhds.mp hrun (ε/4) hq,Metric.tendsto_nhds.mp hf (ε/4) hq]
    with n hn hn'
  have h₁ := ((F n).nonexpansive (τs n) (fs n) u.val).trans
    (dist_triangle _ f _)
  have h₂ := (T.nonexpansive t u.val f).trans_eq (dist_comm _ _)
  apply (dist_triangle _ ((F n).evolve (τs n) u.val) _).trans_lt
  apply (add_le_add h₁ (dist_triangle _ (T.evolve t u.val) _)).trans_lt
  linarith only [hu,hn,hn',h₂]

end Converging

end NonLocalLib.Application.E6Cylinder.Trajectories

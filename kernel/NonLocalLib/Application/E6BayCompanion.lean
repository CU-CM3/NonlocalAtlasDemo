module

public import NonLocalLib.Application.E6BayHarmonic
public import NonLocalLib.Application.E6BayStrips
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patching the local extensions by uniqueness of the harmonic lift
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

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

variable {q : ℝ≥0 → bounded ν} {W : Curve H} {b : ℝ}

variable {G : ℝ → H}

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem recover_bounded (S : Scheme T hm c J Z) (hR : Limit J R.run) (f : bounded ν) :
    ∃ W, Evolution T hm c f (fun t => R.run t f) W := by
  obtain ⟨d,W,hp,hd,hb,hv⟩ := S.extract f
  exact ⟨W,hR.start f,S.toCompare.time S.approx hR f,
    fun _ hB hf => S.toCompare.bound_time hR hB hf,hb,
    S.identify hR f hp hd hv,S.passage hR f hp hd hv⟩

/-- The same extension works on overlapping strips. Only the trace and
orthogonality of the lifts are used to identify them. -/
structure Companion (T : H →L[ℝ] Base ν) (hm : 0 < m) (c : ℝ)
    (R : Flow (bounded ν)) (w : ℝ → Lp ℝ 1 ν) (G : ℝ → H) : Prop where
  run : Restart R w
  lift : ∀ t, ∀ ht : 0 < t, Optimal T (state hm ⟨w t,run.smooth t ht⟩) (G t)
  earlier : ∀ a, ∀ ha : 0 < a, ∃ W : Curve H,
    Evolution T hm c ⟨w a,run.smooth a ha⟩ (fun t => R.run t ⟨w a,run.smooth a ha⟩) W ∧
    ∀ᵐ t ∂volume.restrict (Ioi a), G t = W (t-a)

theorem Restart.companion (h : Restart R w) (S : Scheme T hm c J Z) (hR : Limit J R.run) :
    ∃ G, Companion T hm c R w G := by
  have hex (t : ℝ) : ∃ P, ∀ ht : 0 < t, Optimal T (state hm ⟨w t,h.smooth t ht⟩) P := by
    by_cases ht : 0 < t
    · obtain ⟨P,hp⟩ := h.lift S hR ht
      exact ⟨P,fun _ => hp⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  choose G hG using hex
  refine ⟨G,h,hG,?_⟩
  intro a ha
  obtain ⟨W,hW⟩ := recover_bounded S hR ⟨w a,h.smooth a ha⟩
  refine ⟨W,hW,?_⟩
  have ht := optimal_ae hW.equation S.positive hW.trace
  rw [ae_restrict_iff' measurableSet_Ioi] at ht ⊢
  filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae ht]
    with t hh ht
  have hx := hh (sub_pos.mpr ht)
  rw [h.shifted ha ht] at hx
  exact (hG t (ha.trans ht)).unique hx

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet

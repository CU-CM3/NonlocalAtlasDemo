module

public import NonLocalLib.Application.E6BayEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic lifts on all positive strips after restarting from bounded data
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

structure Restart (R : Flow (bounded ν)) (w : ℝ → Lp ℝ 1 ν) : Prop where
  smooth : ∀ t > 0, w t ∈ bounded ν
  shift : ∀ s > 0, ∀ t > s, R.evolve (t-s).toNNReal (w s) = w t

omit [IsFiniteMeasure ν] in
theorem Restart.shifted (h : Restart R w) {s : ℝ} (hs : 0 < s) (ht : s < t) :
    R.run (t-s).toNNReal ⟨w s,h.smooth s hs⟩ = ⟨w t,h.smooth t (hs.trans ht)⟩ := by
  apply Subtype.ext
  rw [← R.agree]
  exact h.shift s hs t ht

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem Restart.lift (h : Restart R w) (S : Scheme T hm c J Z) (hL : Limit J R.run) (ht : 0 < t) :
    ∃ P, Optimal T (state hm ⟨w t,h.smooth t ht⟩) P := by
  have hp := half_pos ht
  have hq := half_lt_self ht
  obtain ⟨P,hP⟩ := after_step S hL (Real.toNNReal_pos.mpr (sub_pos.mpr hq))
    ⟨w (t/2),h.smooth _ hp⟩
  rw [h.shifted hp hq] at hP
  exact ⟨P,hP⟩

theorem Restart.control (h : Restart R w) (S : Scheme T hm c J Z) (hL : Limit J R.run) (ha : 0 < a) :
    ∃ D, Control ν a (fun t => zed m (w t)) D := by
  have hex (t : ℝ) : ∃ P, ∀ ht : 0 < t, Optimal T (state hm ⟨w t,h.smooth t ht⟩) P := by
    by_cases ht : 0 < t
    · obtain ⟨P,hp⟩ := h.lift S hL ht
      exact ⟨P,fun _ => hp⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  choose A hA using hex
  refine ⟨fun t => c*constant m*‖A t‖^2,fun _ _ => mul_nonneg
    (mul_nonneg S.positive.le (constant_pos _).le) (sq_nonneg _),
    fun _ _ => zed_meas hm _,fun s hs => zed_sq hm ⟨w s,h.smooth s (ha.trans_le hs)⟩,?_⟩
  intro s hs r hr
  have hp := ha.trans_le hs
  have ht := Real.toNNReal_pos.mpr (sub_pos.mpr hr)
  have hG := hA r (hp.trans hr)
  have hh := after_cost S hL (hA s hp).trace ht (G := A r)
    (by rw [h.shifted hp hr]; exact hG)
  rw [h.shifted hp hr,Real.coe_toNNReal _ (sub_nonneg.mpr hr.le)] at hh
  exact hh.trans_eq (by ring)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet

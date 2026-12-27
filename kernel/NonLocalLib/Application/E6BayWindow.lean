module

public import NonLocalLib.Application.E6BayCompanion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting a compact time-dependent test away from the initial time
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

theorem equation_window (he : Equation T c q W) (d : ℝ)
    {P : ℝ → H} (hp : Continuous P) (hk : HasCompactSupport P)
    {z : ℝ → Base ν} (hz : Continuous z) (hd : ∀ t, HasDerivAt (fun s => T (P s)) (z t) t) :
    (∫ t : ℝ, ⟪data (q (t-d).toNNReal),z t⟫) = c * ∫ t, ⟪W (t-d),P t⟫ := by
  have h : HasCompactSupport (fun t => P (t+d)) :=
    hk.comp_homeomorph (Homeomorph.addRight d)
  have he' := he (fun t => P (t+d)) (fun t => T (P (t+d))) (fun t => z (t+d))
    ((hp.comp (continuous_id.add continuous_const)).memLp_of_hasCompactSupport h)
    (fun _ => rfl) (h.comp_left (map_zero _)) (fun t => (hd (t+d)).comp_add_const t d)
    (hz.comp (continuous_id.add continuous_const))
  rw [← integral_add_right_eq_self (fun t : ℝ => ⟪data (q (t-d).toNNReal),z t⟫) d,
    ← integral_add_right_eq_self (fun t : ℝ => ⟪W (t-d),P t⟫) d]
  simpa only [add_sub_cancel_right] using he'

theorem Companion.window (hv : Companion T hm c R w G)
    (ha : 0 < a) {P : ℝ → H} (hp : Continuous P) (hk : HasCompactSupport P)
    {z : ℝ → Base ν} (hz : Continuous z) (hd : ∀ t, HasDerivAt (fun s => T (P s)) (z t) t)
    (h₀ : ∀ t ≤ a, P t = 0 ∧ z t = 0)
    {A : ℝ → ℝ} (hA : ∀ t ≤ a, A t = 0)
    (hx : ∀ t > a, ∀ u : bounded ν, u.val = w t → A t = ⟪data u,z t⟫)
    (hs : ∀ f : bounded ν, Continuous fun t : ℝ => data (R.run t.toNNReal f)) :
    Integrable A ∧ Integrable (fun t => ⟪G t,P t⟫) ∧
    (∫ t, A t) = c * ∫ t, ⟪G t,P t⟫ := by
  obtain ⟨W,hW,he⟩ := hv.earlier a ha
  let f : bounded ν := ⟨w a,hv.run.smooth a ha⟩
  have ex : A = fun t => ⟪data (R.run (t-a).toNNReal f),z t⟫ := by
    funext t
    rcases le_or_gt t a with ht|ht
    · rw [hA t ht,(h₀ t ht).2,inner_zero_right]
    exact hx t ht _ ((R.agree _ _).symm.trans (hv.run.shift a ha t ht))
  have ey : (fun t => ⟪G t,P t⟫) =ᵐ[volume] fun t => ⟪W (t-a),P t⟫ := by
    rw [ae_restrict_iff' measurableSet_Ioi] at he
    filter_upwards [he] with t ht
    rcases le_or_gt t a with hl|hl
    · simp [(h₀ t hl).1]
    rw [ht hl]
  have hp' : HasCompactSupport (fun t => T (P t)) := hk.comp_left (map_zero _)
  have hq : HasCompactSupport z :=
    (show z = deriv (fun t => T (P t)) from funext fun t => (hd t).deriv.symm) ▸ hp'.deriv
  rw [ex,integral_congr_ae ey]
  refine ⟨?_,?_,equation_window hW.equation a hp hk hz hd⟩
  · apply (((hs f).comp (continuous_id.sub continuous_const)).inner hz).integrable_of_hasCompactSupport
    apply hq.isCompact.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun t ht => subset_tsupport z fun e => ht (by simp [e]))
      (isClosed_tsupport _)
  · have h₁ : MemLp (fun t => W (t-a)) 2 volume :=
      (Lp.memLp W).comp_measurePreserving (measurePreserving_sub_right volume a)
    exact (inner_int h₁ (hp.memLp_of_hasCompactSupport hk)).congr ey.symm

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet

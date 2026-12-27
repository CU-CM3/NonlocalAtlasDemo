module

public import NonLocalLib.Application.E6ChamberConverging
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From moving observation times to uniform convergence on the whole half-line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {U : ℝ≥0 → Y} {V : ℕ → ℝ≥0 → Y}

theorem compact_interval (hu : Continuous U)
    (ht : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (v : ℕ → ℝ≥0) t,
      Tendsto v atTop (𝓝 t) → Tendsto (fun n => V (j n) (v n)) atTop (𝓝 (U t)))
    (T : ℝ≥0) : TendstoUniformlyOn V U atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra bad
  let P := fun n => ¬ ∀ t ∈ Icc 0 T, dist (U t) (V n t) < ε
  obtain ⟨j,hj,hbad⟩ := subseq_forall_of_frequently
    (x := fun n : ℕ => n) (p := P) tendsto_id (not_eventually.mp bad)
  unfold P at hbad
  push Not at hbad
  choose v hv hd using hbad
  obtain ⟨t,_,k,hk,hv'⟩ := isCompact_Icc.tendsto_subseq hv
  have h := ((hu.tendsto t).comp hv').dist (ht (j ∘ k)
    (hj.comp hk.tendsto_atTop) (v ∘ k) t hv')
  rw [dist_self] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact (hd (k n)).not_gt hn

/-- Only the limiting solution is required to decay. Contraction and
the value at the finite cutoff then control the entire moving tail. -/
theorem half_line (hu : Continuous U)
    (ht : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (v : ℕ → ℝ≥0) t,
      Tendsto v atTop (𝓝 t) → Tendsto (fun n => V (j n) (v n)) atTop (𝓝 (U t)))
    (hm : Antitone (fun t => ‖U t‖)) (hn : ∀ n, Antitone (fun t => ‖V n t‖))
    (hz : Tendsto (fun t => ‖U t‖) atTop (𝓝 0)) : TendstoUniformly V U atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,hT⟩ := (hz.eventually (gt_mem_nhds hp)).exists
  have hc := Metric.tendstoUniformlyOn_iff.mp (compact_interval hu ht T) ε hε
  have h := (ht id tendsto_id (fun _ => T) T tendsto_const_nhds).norm.eventually
    (gt_mem_nhds (show ‖U T‖ < ε/2 by linarith only [hT,hε]))
  filter_upwards [hc,h] with n hn' h'
  intro t
  rcases le_total t T with he|he
  · exact hn' t ⟨bot_le,he⟩
  have h₁ := (hm he).trans_lt hT
  have h₂ := (hn n he).trans_lt h'
  exact (dist_le_norm_add_norm _ _).trans_lt ((add_lt_add h₁ h₂).trans
    (by linarith only [hε]))

end NonLocalLib.Application.E6Cylinder.Trajectories

module

public import NonLocalLib.Kernel.Gamma
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extending a lower bound known on energy-bounded sequences

A uniform comparison on fixed states supplies a constant recovery
sequence. The singular energy domain is encoded by the value infinity.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace NonLocalLib.Kernel.Gamma

variable {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞}

/-- A spatial lower bound which can be applied only when the energies
of the chosen sequence have a common finite upper bound. -/
def BoundedLower (F : ℕ → X → ℝ≥0∞) (G : X → ℝ≥0∞) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → X) (x : X), Tendsto z atTop (𝓝 x) →
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, F (φ n) (z n) ≤ C) →
    G x ≤ liminf (fun n => F (φ n) (z n)) atTop

theorem BoundedLower.lower (h : BoundedLower F G) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (z : ℕ → X) (x : X) (hz : Tendsto z atTop (𝓝 x)) :
    G x ≤ liminf (fun n => F (φ n) (z n)) atTop := by
  by_contra! hbad
  obtain ⟨c, hc, hx⟩ := exists_between hbad
  obtain ⟨ψ, hψ, hsmall⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt isCobounded_ge_of_top hc)
  have hl := h (φ ∘ ψ) (hφ.comp hψ) (z ∘ ψ) x (hz.comp hψ.tendsto_atTop)
    ⟨c, hx.trans_le le_top, fun n => (hsmall n).le⟩
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf (hx.trans_le hl)).exists
  exact hn.not_ge (hsmall n).le

/-- Fixed-state upper comparison supplies both bounds, including
convergence to infinity outside the finite energy domain. -/
theorem BoundedLower.pointwise (h : BoundedLower F G)
    (upper : ∀ x, G x < ⊤ → ∀ n, F n x ≤ G x) (x : X) :
    Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact eventually_lt_of_lt_liminf
      (ha.trans_le (h.lower id strictMono_id _ x tendsto_const_nhds))
  · exact Eventually.of_forall fun n => (upper x (hb.trans_le le_top) n).trans_lt hb

theorem BoundedLower.limit (h : BoundedLower F G)
    (upper : ∀ x, G x < ⊤ → ∀ n, F n x ≤ G x) : Limit F G :=
  ⟨h.lower, fun x => ⟨fun _ => x, tendsto_const_nhds,
    (h.pointwise upper x).limsup_eq.le⟩⟩

/-- The spatial lower bound and fixed-state comparison also give
closed sublevel sets of the limiting energy. -/
theorem BoundedLower.lsc [SequentialSpace X] (h : BoundedLower F G)
    (upper : ∀ x, G x < ⊤ → ∀ n, F n x ≤ G x) : LowerSemicontinuous G := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine IsSeqClosed.isClosed fun z x hz hx => ?_
  change G x ≤ c
  by_contra! hbad
  have hl := h.lower id strictMono_id z x hx
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf (hbad.trans_le hl)).exists
  have hle : G (z n) ≤ c := hz n
  exact hn.not_ge ((upper _ (hle.trans_lt (hbad.trans_le le_top)) n).trans hle)

end NonLocalLib.Kernel.Gamma

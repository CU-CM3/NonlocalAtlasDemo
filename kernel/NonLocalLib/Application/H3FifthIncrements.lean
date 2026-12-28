module

public import NonLocalLib.Application.H3FifthTight
public import NonLocalLib.Application.H3FifthSpatialGrid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The actual short-time increment estimate for the normalized spatial walk
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {m n k : ℕ}
variable [CompleteSpace E] {V : W → E} {η : ℝ≥0∞}
variable [NormedSpace ℝ E] {B : ℕ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E}


def normalized (B : ℕ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) :=
  B n (walk Y n ω)

def spatial (B : ℕ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (n : ℕ) (t : ℝ) (ω : Ω) :=
  B n (walk Y (cell n t) ω)

omit [CompleteSpace E] in
theorem increment_event (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (B : ℕ → E ≃L[ℝ] E)
    (n : ℕ) (hst : s ≤ t) (ε : ℝ) :
    P {ω | ε < ‖spatial B Y n t ω - spatial B Y n s ω‖} =
    P {ω | ε < ‖B n (walk Y (cell n t-cell n s) ω)‖} := by
  have he := independent_block hm hi hd (cell n s) (cell n t-cell n s)
  let D := {x : E | ε < ‖B n x‖}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (B n).continuous.measurable.norm
  have hh := congrArg (fun μ : Measure E => μ D) he.map_eq
  rw [Measure.map_apply_of_aemeasurable he.aemeasurable_fst hD,
    Measure.map_apply_of_aemeasurable he.aemeasurable_snd hD] at hh
  simp only [spatial,← map_sub,walk_diff (cell_mono n hst)]
  exact hh

theorem one_side (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h : Regular B K) (law : TendstoInDistribution (normalized B Y) atTop V (fun _ => P) Q)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ δ →
      P {ω | ε < ‖spatial B Y n t ω - spatial B Y n s ω‖} < η := by
  obtain ⟨R,hR,hq⟩ := marginal_tight law hη
  obtain ⟨δ,hδ,hg⟩ := h.grid (div_pos he hR)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hg] with n hn
  intro s t hs hst ht
  rcases (cell_mono n hst).eq_or_lt with heq|hlt
  · simp [spatial,heq,not_lt.mpr he.le,hη]
  rw [increment_event hm hi hd B n hst]
  let m := cell n t-cell n s
  have hl : ‖ratio B n m‖ * R < ε := (lt_div_iff₀ hR).mp (hn s t hs hst ht hlt)
  refine lt_of_le_of_lt (measure_mono ?_) (hq m)
  intro ω hω
  change ε < ‖B n (walk Y m ω)‖ at hω
  change R < ‖B m (walk Y m ω)‖
  by_contra! hh
  rw [← ratio_value B n m (walk Y m ω)] at hω
  exact hl.not_ge ((hω.trans_le ((ratio B n m).le_opNorm_of_le hh)).le)

-- claim: H3-t4-1@1
/-- Journal pp. 630–631. The probability bound (4.1) in epsilon form,
uniform over all nonnegative observation pairs. The inputs are iid vector
jumps, convergence (2.8), and the compact-ratio form of regular variation.
No block law or tightness conclusion is assumed. -/
theorem short_increments (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h : Regular B K) (law : TendstoInDistribution (normalized B Y) atTop V (fun _ => P) Q)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |s-t| ≤ δ →
      P {ω | ε < ‖spatial B Y n t ω - spatial B Y n s ω‖} < η := by
  obtain ⟨δ,hδ,h₁⟩ := one_side hm hi hd h law he hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁] with n hn
  intro s t hs ht hst
  rcases le_total s t with h'|h'
  · exact hn s t hs h' (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')] at hst)
  simp_rw [norm_sub_rev (spatial B Y n t _)]
  exact hn t s ht h' (by rwa [abs_of_nonneg (sub_nonneg.mpr h')] at hst)

#print axioms short_increments

end Spatial

end NonLocalLib.Application.H3Fifth

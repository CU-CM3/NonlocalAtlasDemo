module

public import NonLocalLib.Application.H3FifthPayoffError

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Typical-clock approximation for varying test functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace Payoff
variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [ProperSpace D]
    {F : ℕ → D → ℝ} {f : D → ℝ} {C : ℝ}

omit [SecondCountableTopology D] [ProperSpace D] in
theorem fixed {ι : Type*} {l : Filter ι} {X : ι → Ω → D} {Y : W → D}
    (hx : TendstoInDistribution X l Y (fun _ => P) Q)
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) l (𝓝 (∫ w, f (Y w) ∂Q)) := by
  have hd (x y : D) : dist (f x) (f y) ≤ 2*C := by
    linarith [dist_le_norm_add_norm (f x) (f y),hb x,hb y]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hx.tendsto
    (BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (2*C) hd)
  change Tendsto (fun n => ∫ x, f x ∂P.map (X n)) l (𝓝 (∫ x, f x ∂Q.map Y)) at ht
  rw [integral_map hx.aemeasurable_limit hf.aestronglyMeasurable] at ht
  exact ht.congr (fun n => integral_map (hx.forall_aemeasurable n) hf.aestronglyMeasurable)

theorem EvenTail.expectation {X : ℕ → Ω → D} {Y : W → D}
    (h : EvenTail F) (hp : PointLimit F f)
    (hx : TendstoInDistribution X atTop Y (fun _ => P) Q) (hm : ∀ n, Measurable (X n))
    (hs : ∀ n, Measurable (F n)) (hc : 0 < C)
    (hb : ∀ n x, ‖F n x‖ ≤ C) (hb' : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ ω, F n (X n ω) ∂P) atTop (𝓝 (∫ w, f (Y w) ∂Q)) := by
  have hf := h.continuous hp
  have ht := fixed hx hf hb'
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/2/(4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,_,hR⟩ := Spatial.marginal_tight hx (ENNReal.ofReal_pos.mpr hδ)
  have hk := h.compact hp (isCompact_closedBall (0:D) R) (show 0 < ε/2/2 by positivity)
  filter_upwards [hk,Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn ha
  let B := {ω | R < ‖X n ω‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hm n).norm
  have ht' : P.real B ≤ δ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR n).le
    rwa [ENNReal.toReal_ofReal hδ.le] at hh
  have hh := exceptional (P := P) ((hs n).comp (hm n)) (hf.measurable.comp (hm n))
    (fun ω => hb n (X n ω)) (fun ω => hb' (X n ω)) hB
    (show 0 < ε/2/2 by positivity) (fun ω hω => hn _ (by
      have h₁ : ‖X n ω‖ ≤ R := le_of_not_gt hω
      simpa using h₁))
  exact (dist_triangle _ (∫ ω, f (X n ω) ∂P) _).trans_lt
    (by simpa only [add_halves,comp_apply] using add_lt_add_of_le_of_lt (hh.trans (small_event hc ht')) ha)

#print axioms EvenTail.expectation

end Payoff

end NonLocalLib.Application.H3Fifth

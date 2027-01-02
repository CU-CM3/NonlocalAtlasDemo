module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7PrintedTail
public import NonLocalLib.Application.G7Holder
public import NonLocalLib.Application.G7Failure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Outer probability control for equation (23)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

def could (n : ℕ) (h α C : ℝ) : Set (Fin n → UnitAddCircle) :=
  {z | ¬(∃! u, equation z h u) ∨ ∃ u, equation z h u ∧ estimate z h α C u}

def chance (n : ℕ) (h α C : ℝ) := (sample law n).real (could n h α C)

variable {w : ℕ → ℝ} {α C δ : ℝ}

theorem tail (H : Regime w) (ha : 0 < α) (hc : 0 < C) :
    ∀ᶠ n in atTop, chance n (w n) α C ≤ 1/(n:ℝ)^2 := by
  have ht : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [prepared H,(error_zero H).eventually (gt_mem_nhds ht),
    (holder_zero H ha C).eventually (gt_mem_nhds ht),eventually_gt_atTop 0] with n hn he hr hp
  obtain ⟨B,_,hb,hg⟩ := bound_sample (w n) n
  refine (measureReal_mono ?_).trans hb
  intro z hz
  by_contra h
  have hu := regular hp hn.1 hn.2.1 (hg z h hn)
  rcases hz with ht'|⟨u,heu,hh⟩
  · exact ht' hu.unique
  exact violates ha hc hu he hr heu hh

theorem chance_zero (H : Regime w) (ha : 0 < α) (hc : 0 < C) :
    Tendsto (fun n => chance n (w n) α C) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inverse_zero
    (Eventually.of_forall fun _ => measureReal_nonneg) (tail H ha hc)

-- claim: G7-t2@2
/-- For d = 1, p = 2, the event in (23) has vanishing outer probability.
Even allowing every sample lacking uniqueness leaves this conclusion unchanged. -/
theorem endpoint_holder : Allowed ∧ ∀ w, Regime w → ∀ α : ℝ, 0 < α →
    ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ →
      (∀ᵐ x ∂iid, ∀ᶠ n in atTop, ∀ u, equation (first n x) (w n) u →
        ¬estimate (first n x) (w n) α C u) ∧
      Tendsto (fun n => chance n (w n) α C) atTop (𝓝 0) ∧
      Tendsto (fun n => lower n (w n) C δ) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, chance n (w n) α C ≤ 1/(n:ℝ)^2 ∧
        chance n (w n) α C < lower n (w n) C δ := by
  refine ⟨allowed,fun w H α ha C hc δ hd => ?_⟩
  have hu := chance_zero H ha hc
  have hl := lower_one H C hd
  exact ⟨eventual_failure H ha hc,hu,hl,(tail H ha hc).and
    (by
      filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
        hl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hm
      exact lt_trans hn hm)⟩

#print axioms endpoint_holder

end NonLocalLib.Application.G7.Endpoint

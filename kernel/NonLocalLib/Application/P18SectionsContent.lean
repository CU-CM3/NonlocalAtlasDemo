module

public import NonLocalLib.Application.P18Length
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open covers at fixed scale for the length of a crack
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {r : ℝ≥0∞} {A : Set Plane}

/-- Open covers permit upper estimates to persist at nearby times. -/
def cost (r : ℝ≥0∞) (A : Set Plane) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set Plane) (_ : A ⊆ ⋃ n, U n) (_ : ∀ n, IsOpen (U n))
    (_ : ∀ n, ediam (U n) ≤ r), ∑' n, ediam (U n)

theorem cost_le (hr : 0 < r) (U : ℕ → Set Plane) (hu : A ⊆ ⋃ n, U n)
    (hd : ∀ n, ediam (U n) ≤ r/2) : cost r A ≤ ∑' n, ediam (U n) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _
  obtain ⟨b,hb,hs⟩ := ENNReal.exists_pos_sum_of_countable
    (ne_of_gt (lt_min (ENNReal.half_pos hr.ne') (ENNReal.coe_pos.mpr he))) ℕ
  let V := fun n => thickening ((b n / 2 : ℝ≥0) : ℝ) (U n)
  have hc : A ⊆ ⋃ n, V n := hu.trans (iUnion_mono fun n =>
    self_subset_thickening (NNReal.coe_pos.mpr (half_pos (hb n))) (U n))
  have h (n : ℕ) : ediam (V n) ≤ ediam (U n) + (b n : ℝ≥0∞) := by
    apply (ediam_thickening_le (b n / 2)).trans
    rw [ENNReal.coe_div (by norm_num : (2:ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
      two_mul,ENNReal.add_halves]
  have hV (n : ℕ) : ediam (V n) ≤ r := by
    have hl : (b n : ℝ≥0∞) ≤ r/2 :=
      (le_tsum (fun i => (b i : ℝ≥0∞)) n).trans
        (hs.le.trans (min_le_left _ _))
    exact (h n).trans ((add_le_add (hd n) hl).trans_eq (ENNReal.add_halves _))
  refine iInf_le_of_le V (iInf_le_of_le hc (iInf_le_of_le (fun _ => isOpen_thickening)
    (iInf_le_of_le hV ?_)))
  apply (tsum_le_tsum (f := fun n => ediam (V n))
    (g := fun n => ediam (U n) + (b n : ℝ≥0∞)) h).trans
  rw [tsum_add]
  exact add_le_add le_rfl (hs.le.trans (min_le_right _ _))

theorem covers (A : Set Plane) : μH[1] A = ⨆ n : ℕ, cost ((n:ℝ≥0∞)⁻¹) A := by
  rw [Measure.hausdorffMeasure_apply]
  have he (s : Set Plane) : (⨆ _ : s.Nonempty, ediam s ^ (1:ℝ)) = ediam s := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    · simp [h]
  simp only [he]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    refine le_iSup_of_le n (le_iInf fun U => le_iInf fun hu => le_iInf fun _ =>
      le_iInf fun hd => ?_)
    exact iInf_le_of_le U (iInf_le_of_le hu (iInf_le_of_le
      (fun i => (hd i).trans hn.le) le_rfl))
  refine iSup_le fun n => ?_
  have h : 0 < (n:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
  refine le_iSup₂_of_le ((n:ℝ≥0∞)⁻¹/2) (ENNReal.half_pos h.ne') ?_
  exact le_iInf fun U => le_iInf fun hu => le_iInf fun hd => cost_le h U hu hd

end NonLocalLib.Application.P18.Sections

module

public import NonLocalLib.Application.H3FifthRegularPaths
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The measurable last completed wait with zero-length waits allowed
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}

variable {J : ℕ → Ω → ℝ} {g : ℝ → ℝ}

/-- The renewal count (2.1). The value at negative times is fixed as zero.
The waiting path version only changes a null set under the theorem. -/
def renewals (J : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) :=
  if 0 ≤ t then sSup {n | totals (version J) ω n ≤ t} else 0

omit [MeasurableSpace Ω] in
theorem monotone_totals (J : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (totals (version J) ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [totals,totals,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (version_at J ω n).1

omit [MeasurableSpace Ω] in
theorem renewal_iff (J : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    n ≤ renewals J ω t ↔ totals (version J) ω n ≤ t := by
  let B := {n | totals (version J) ω n ≤ t}
  have hn : B.Nonempty := ⟨0,by simpa [B,totals] using ht⟩
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨k,hk⟩ := (version_at J ω m).2
  have hB : B.Finite := (Set.finite_Iio k).subset (by
    intro j hj
    exact lt_of_not_ge (fun hjk =>
      (hm.trans hk).not_ge ((monotone_totals J ω hjk).trans hj)))
  simp only [renewals,ht,↓reduceIte]
  exact ⟨fun h => (monotone_totals J ω h).trans (hn.csSup_mem hB),
    fun h => le_csSup hB.bddAbove h⟩

theorem renewals_measurable (hm : ∀ n, Measurable (J n)) (t : ℝ) :
    Measurable (fun ω => renewals J ω t) := by
  by_cases ht : 0 ≤ t
  · apply measurable_of_Ici
    intro n
    have he : (fun ω => renewals J ω t) ⁻¹' Ici n = {ω | totals (version J) ω n ≤ t} := by
      ext ω
      exact renewal_iff J ω t ht n
    rw [he]
    exact measurableSet_le (totals_measurable (version_measurable hm) _) measurable_const
  simp only [renewals,ht,↓reduceIte]
  exact measurable_const

#print axioms renewals_measurable

end Renewal

end NonLocalLib.Application.H3Fifth

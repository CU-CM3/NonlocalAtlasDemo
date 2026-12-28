module

public import NonLocalLib.Application.I6FifthStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The true cellwise constant control set and its box constraints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational

abbrev controls (T : Board d h C N ι σ) := Cylinder.controlSpace (baseVol T) (piece T)

def discreteBox (T : Board d h C N ι σ) (a b : ℝ) :=
  box (baseVol T) a b ∩ (controls T : Set (Lp ℝ 2 (baseVol T)))

theorem box_bounded {a b : ℝ} {u : Lp ℝ 2 (baseVol T)} (hu : u ∈ box (baseVol T) a b) :
    MemLp (⇑u) ∞ (baseVol T) := by
  apply MemLp.of_bound (Lp.aestronglyMeasurable u) (|a| + |b|)
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1,neg_abs_le a,abs_nonneg b],
    by linarith [hx.2,le_abs_self b,abs_nonneg a]⟩

namespace Physical
variable (P : Physical T A ρ)
include P

theorem step_box {a b : ℝ} (r : ι → ℝ) :
    step T r ∈ box (baseVol T) a b ↔ ∀ i, r i ∈ Icc a b := by
  constructor
  · intro hz i
    have hh : ∀ᵐ x ∂(baseVol T).restrict (piece T i), r i ∈ Icc a b := by
      filter_upwards [P.step_piece r i,hz.filter_mono (ae_mono Measure.restrict_le_self)] with x he h
      exact he ▸ h
    have hn : (baseVol T).restrict (piece T i) ≠ 0 := by
      rw [baseVol_piece]
      intro h0
      have h := (T.K i).R.pos
      have hm : volume (piece T i) = 0 := by rw [← Measure.restrict_apply_univ,h0]; simp
      exact h.ne' (by rw [Measure.real,← show piece T i = (T.K i).R.cell by rfl,hm,ENNReal.toReal_zero])
    let _ := NeZero.mk hn
    exact hh.exists.choose_spec
  intro h
  have he (i : ι) := (ae_restrict_iff' (compact_piece T i).measurableSet).mp (P.step_piece r i)
  filter_upwards [P.partition.cover,ae_all_iff.mpr he] with x hx he'
  obtain ⟨i,hi⟩ := hx
  rw [he' i hi]
  exact h i

-- claim: I6-t5-16@1
/-- The admissible P₀ controls are precisely the arrays of cell values
in the scalar box. Boundedness in L∞ follows with no extra hypothesis. -/
theorem exact_box {a b : ℝ} (u : Lp ℝ 2 (baseVol T)) :
    u ∈ discreteBox T a b ↔
      MemLp (⇑u) ∞ (baseVol T) ∧ ∃ r : ι → ℝ, (∀ i, r i ∈ Icc a b) ∧ step T r = u := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := P.step_onto u h.2
    exact ⟨box_bounded h.1,r,(P.step_box r).mp (hr.symm ▸ h.1),hr⟩
  rintro ⟨_,r,hr,rfl⟩
  exact ⟨(P.step_box r).mpr hr,P.step_mem r⟩

#print axioms exact_box

end Physical

end NonLocalLib.Application.I6.Graded.Fifth

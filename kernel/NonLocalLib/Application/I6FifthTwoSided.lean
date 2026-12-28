module

public import NonLocalLib.Application.I6FifthEnumeration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided mesh cardinality bounds with explicit geometric constants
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
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)


open LinearCell
variable [Nonempty ι] {Q κ r : ℝ} {M : ℕ}

theorem count_lower (hd : R.distinct) (hM : 0 < M)
    (diam : h = κ/(M:ℝ)) (hr : 0 < r) {z : Plane d}
    (hb : closedBall z r ⊆ body R.board) :
    (r/(2*κ)*M)^d ≤ (Fintype.card ι:ℝ) := by
  have hm : (0:ℝ) < M := by positivity
  have hk := (eq_div_iff hm.ne').mp diam
  have hp := R.positive
  have h₁ : volume.real (body R.board) ≤ (Fintype.card ι:ℝ)*volumeScale d h := by
    rw [R.sum_volume hd]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (R.S i).upper)).trans
    simp
  apply le_of_mul_le_mul_right _ R.scale_pos
  apply le_trans _ ((measureReal_mono hb (compact_body R.board).measure_ne_top).trans h₁)
  rw [volumeScale,Measure.addHaar_real_closedBall' volume z hr.le,
    Measure.addHaar_real_closedBall' volume (0:Plane d) (r := 2*h) (by positivity)]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,← mul_assoc,← mul_pow]
  rw [show r/(2*κ)*M*2*h = r by rw [← hk]; field_simp]

-- claim: I6-t5-3@1
/-- Two-sided volume comparison gives the cell count at the prescribed mesh size. -/
theorem counts (hd : R.distinct) (hM : 0 < M)
    (diam : h = κ/(M:ℝ)) (hr : 0 < r) (hq : 1 ≤ Q) {z w : Plane d}
    (ha : closedBall z r ⊆ body R.board)
    (hb : body R.board ⊆ closedBall w (Q*κ/C)) :
    (r/(2*κ)*M)^d ≤ (Fintype.card ι:ℝ) ∧
    (Fintype.card ι:ℝ) ≤ (Q*M)^d :=
  ⟨R.count_lower hd hM diam hr ha,R.enumeration hd hM diam hq hb⟩

#print axioms counts

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth

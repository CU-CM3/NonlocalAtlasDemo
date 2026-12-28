module

public import NonLocalLib.Application.I6FifthPhysicalGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell count from quasi-uniformity and a fixed enclosing ball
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
variable [Nonempty ι]

theorem count_volume (hd : R.distinct) :
    (Fintype.card ι:ℝ) * volumeScale d h ≤ (2*C)^d * volume.real (body R.board) := by
  rw [R.sum_volume hd,Finset.mul_sum]
  have he : (Fintype.card ι:ℝ) * volumeScale d h = ∑ _ : ι, volumeScale d h := by
    simp
  rw [he]
  exact Finset.sum_le_sum (fun i _ => (R.S i).lower)

-- claim: I6-t5-3@1
/-- Let Q bound the product of the inradius ratio and the enclosing
radius divided by the fixed horizontal scale κ. The discrete count
used for the rate then follows from physical geometry. -/
theorem enumeration {Q κ : ℝ} {M : ℕ} (hd : R.distinct) (hM : 0 < M)
    (diam : h = κ/(M:ℝ)) (hq : 1 ≤ Q) {z : Plane d}
    (hb : body R.board ⊆ closedBall z (Q*κ/C)) :
    (Fintype.card ι:ℝ) ≤ (Q*M)^d := by
  have hm : (0:ℝ) < M := by positivity
  have hk := (eq_div_iff hm.ne').mp diam
  have hp := R.positive
  have hc := zero_lt_one.trans_le (R.S (Classical.arbitrary ι)).large
  have hκ : 0 < κ := hk ▸ mul_pos hp hm
  apply le_of_mul_le_mul_right _ R.scale_pos
  apply (R.count_volume hd).trans
  apply (mul_le_mul_of_nonneg_left
    (measureReal_mono hb measure_closedBall_lt_top.ne) (by positivity : 0 ≤ (2*C)^d)).trans
  rw [volumeScale,Measure.addHaar_real_closedBall' volume z (by positivity),
    Measure.addHaar_real_closedBall' volume (0:Plane d) (r := 2*h) (by positivity)]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,← mul_assoc,← mul_pow]
  rw [show 2*C*(Q*κ/C) = Q*M*(2*h) by rw [← hk]; field_simp,← mul_assoc (Q*M) 2 h]

#print axioms enumeration

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth

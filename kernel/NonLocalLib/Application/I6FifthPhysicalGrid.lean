module

public import NonLocalLib.Application.I6FifthNoOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical partition and uniform measure bounds from simplex geometry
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

include R in
theorem scale_pos : 0 < volumeScale d h := by
  let i := Classical.arbitrary ι
  exact (R.K i).R.pos.trans_le (R.S i).upper

-- claim: I6-t5-16@1
/-- The common scale is the volume of a ball of radius 2h. Only
the inradius ratio and the reference chart speed enter this choice. -/
theorem physical (hd : R.distinct) (ha : 1 ≤ A) (hc : (2*C)^d ≤ A) :
    Physical R.board A (volumeScale d h) where
  positive := R.scale_pos
  factor := ha
  local_id i := (R.S i).loc
  disjoint := R.disjoint hd
  lower i := (R.S i).lower.trans (mul_le_mul_of_nonneg_right hc (R.K i).R.pos.le)
  upper i := (R.S i).upper.trans (le_mul_of_one_le_left R.scale_pos.le ha)

theorem sum_volume (hd : R.distinct) :
    volume.real (body R.board) = ∑ i, volume.real (piece R.board i) := by
  have hp := R.physical hd (le_max_left 1 ((2*C)^d)) (le_max_right _ _)
  have hq := hp.split (integrable_const (1:ℝ))
  simp only [baseVol,setIntegral_const,smul_eq_mul,mul_one] at hq
  exact hq

#print axioms physical
#print axioms sum_volume

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth

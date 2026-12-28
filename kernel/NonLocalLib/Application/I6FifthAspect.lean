module

public import NonLocalLib.Application.I6FifthFootMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-invariant pointwise bounds for dual face weights
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

variable {p : Plane d} {C h : ℝ} {K : Reference.Chart d h}

def cost (d : ℕ) (Q : ℝ) := 4*(1+8*(Q+1))*Q^d

/-- Only ratios of a cell diameter, an inscribed ball size, a patch
radius and the distance to the vertex enter the uniform bound. -/
structure Aspect (D : Disk U) (p : Plane d) (K : Reference.Chart d h) (C : ℝ) : Prop where
  loc : EqOn K.loc id K.R.cell
  small : ‖U.v‖ ≤ h
  size : ∃ (Q s : ℝ) (w : Plane d), 0 < Q ∧ K.R.cell ⊆ ball w (Q*s) ∧
    (U.lip:ℝ)*s ≤ 1/4 ∧ (1+U.lip*‖U.v‖)*s ≤ D.r/4 ∧
    dist p D.z ≤ Q*D.r ∧ cost d Q ≤ C

theorem combine {q x y V G J : ℝ} (hq : 0 ≤ q) (hb : q ≤ J) (hv : 0 ≤ V)
    (hx : V * |x| ≤ G) (hy : V * |y| ≤ G) :
    2 * (V * |(1-q)*x + q*y|) ≤ 2 * ((1+2*J)*G) := by
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hv)
  rw [abs_mul,abs_mul,abs_of_nonneg hq,mul_add,mul_left_comm,mul_left_comm V q]
  have ha : |1-q| ≤ 1+J := by rw [abs_le]; constructor <;> linarith
  linarith only [mul_le_mul ha hx (mul_nonneg hv (abs_nonneg _)) (abs_nonneg _ |>.trans ha),
    mul_le_mul hb hy (mul_nonneg hv (abs_nonneg _)) (hq.trans hb)]

theorem scale (hp : U.level p = 0) (H : D.Aspect p K C) (x : Plane d) :
    2 * (volume.real K.R.cell * |D.density p hp x|) ≤ C := by
  obtain ⟨Q,s,w,hQ,hK,hv,hf,hd,hC⟩ := H.size
  have hi : (1+U.lip*‖U.v‖)*s ≤ (D.shift p hp).r/2 := by
    change _ ≤ D.r/2/2
    linarith
  apply le_trans (combine (inv_pos.mpr (D.weight_pos p)).le (D.weight_bound hd) K.R.pos.le
    (D.point_bound hQ hK hv (by linarith only [hf,D.pos]) x)
    ((D.shift p hp).point_bound hQ hK hv hi x))
  apply le_trans _ hC
  unfold cost
  exact le_of_eq (by ring)

#print axioms scale

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth

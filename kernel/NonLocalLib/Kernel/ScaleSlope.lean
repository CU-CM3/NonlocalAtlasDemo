module
public import NonLocalLib.Kernel.ScaleFit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the unknown affine part by the size of the vertical window
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

theorem scaleFit.increment (h : scaleFit f x s R K)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hR : r ≤ R) (hd : dist y x ≤ r) :
    |smoothScreen f hr y - smoothScreen f hr x| ≤
      K * dist y x + (3*K*R) * (dist y x / r) := by
  obtain ⟨⟨A,hA⟩,hb⟩ := h r hr hs hR
  have hx := hb x (mem_closedBall_self (by positivity))
  have hy := hA y (mem_closedBall.mpr (by linarith))
  have ha : |A (y-x)| ≤ (3*K*R) * (dist y x / r) := by
    by_cases he : y=x
    · simp [he]
    have hpos := dist_pos.mpr he
    let q := r / dist y x
    have hq : 0 < q := div_pos hr hpos
    have heq : dist (x + q • (y-x)) x = r := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hq,← dist_eq_norm]
      unfold q
      field_simp
    have hv : x + q • (y-x) ∈ closedBall x (2*r) := mem_closedBall.mpr (by linarith)
    have hw := hA _ hv
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,heq] at hw
    have hz := hb _ hv
    have hl : q * |A (y-x)| ≤ 3*K*R := by
      rw [← abs_of_pos hq,← abs_mul]
      rw [abs_le] at hx hw hz ⊢
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hR hK]
    apply (mul_le_mul_iff_right₀ hq).mp
    exact hl.trans_eq (by unfold q; field_simp)
  rw [abs_le] at ha hy ⊢
  constructor <;> linarith

#print axioms scaleFit.increment

end NonLocalLib.Kernel.Slicing

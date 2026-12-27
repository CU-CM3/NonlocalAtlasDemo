module

public import NonLocalLib.Application.C13CompactCharts
public import NonLocalLib.Application.C13CompactOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full finite exponent range, including the critical endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)] [NeZero n]

theorem gain (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hlq : p < q) (hq : s*p < n → q ≤ starP n s p) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : LpR n p,
      InP q (smoothOp n p hs w) ∧ size q (smoothOp n p hs w) ≤ M * ‖w‖ := by
  obtain ⟨t,ht,hle,hsub,rfl⟩ := choose_order hp hlq hq
  obtain ⟨L,hL⟩ := smooth_lower (n:=n) hs ht hle hp
  have hlt := hle.trans_lt hl
  obtain ⟨B,hB,h⟩ := sobolev_graph ht hlt hp hsub
  let D := forward n ht hlt hp
  refine ⟨B * (‖D‖ * ‖L‖) + 1,by positivity,fun w => ?_⟩
  rw [hL]
  obtain ⟨hu,hb⟩ := h _ (chart_XS ht hlt hp (L w))
  refine ⟨hu,hb.trans ?_⟩
  rw [forward_eq]
  have e := (D.le_opNorm (L w)).trans (mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg D))
  refine (mul_le_mul_of_nonneg_left e hB.le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_assoc B ‖D‖ ‖L‖]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem graph_mem (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hlq : p ≤ q) (hq : s*p < n → q ≤ starP n s p)
    {z : Graph n p} (hz : XS s z) : InP q z.fst := by
  rcases hlq.eq_or_lt with rfl|lt
  · exact Lp.memLp z.fst
  obtain ⟨w,rfl⟩ := (closure_eq hs hl hp).le hz
  obtain ⟨_,_,h⟩ := gain (n:=n) hs hl hp lt hq
  exact (h w).1

end NonLocalLib.Application.C13.Compact

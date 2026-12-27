module

public import NonLocalLib.Application.C13CompactSemigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting the precise order for a finite Sobolev exponent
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

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem choose_order (hp : 1 < p) (hl : p < q)
    (hq : s*p < n → q ≤ starP n s p) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ t*p < n ∧ starP n t p = q := by
  have h := one_pos.trans hp
  have k := h.trans hl
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let t := n*(q-p)/(q*p)
  have ht : 0 < t := div_pos (mul_pos hn (by linarith)) (by positivity)
  have he : n-t*p = n*p/q := by unfold t;field_simp;ring
  have hd := div_pos (mul_pos hn h) k
  refine ⟨t,ht,?_,by linarith,?_⟩
  · apply le_of_mul_le_mul_right _ h
    by_cases hsub : s*p < n
    · have a := (le_div_iff₀ (sub_pos.mpr hsub)).mp (hq hsub)
      have b : n-s*p ≤ n*p/q := (le_div_iff₀ k).mpr (by rwa [mul_comm])
      linarith
    linarith
  · rw [starP,he]
    field_simp

omit [NeZero n] in
theorem smooth_lower (hs : 0 < s) (ht : 0 < t) (hle : t ≤ s) (hp : 1 < p) :
    ∃ L : LpR n p →L[ℝ] LpR n p, ∀ w, smoothOp n p hs w = smoothOp n p ht (L w) := by
  rcases hle.eq_or_lt with rfl|h
  · exact ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩
  refine ⟨smoothOp n p (sub_pos.mpr h),fun w => ?_⟩
  convert join ht (sub_pos.mpr h) hp w using 2
  congr 1
  ring

end NonLocalLib.Application.C13.Compact

module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectBoundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Bounding the full Bessel parameter by the gradient and the datum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


theorem parameter_bound (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (hΩ : Bornology.IsBounded Ω)
    (φ : LpR n p) : ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ u ∈ boundary Ω hs φ,
      ‖u‖ ≤ M * ‖field n hs hl hp u‖ + D := by
  obtain ⟨K,hK,h⟩ := poincare hs hl hp hΩ
  let A := ‖smoothOp n p (show 0 < 2-s by linarith)‖
  let G := field n hs hl hp
  let M := A*K + ‖back n hs hl hp‖
  have ha : 0 ≤ A := norm_nonneg _
  have hm : 0 ≤ M := add_nonneg (mul_nonneg ha hK.le) (norm_nonneg _)
  refine ⟨M,M * ‖G φ‖ + ‖φ‖,hm,by positivity,fun u hu => ?_⟩
  have hg : ‖u-φ‖ ≤ M * ‖G (u-φ)‖ := by
    refine (inverse_bound hs hl hp (u-φ)).trans ?_
    unfold M G
    rw [add_mul,mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h _ (off Ω hs φ hu)) ha) _
  rw [map_sub] at hg
  have ht := norm_le_norm_sub_add u φ
  have ht' := hg.trans (mul_le_mul_of_nonneg_left (norm_sub_le (G u) (G φ)) hm)
  rw [mul_add] at ht'
  exact ht.trans ((add_le_add_left ht' _).trans_eq (add_assoc _ _ _))

end NonLocalLib.Application.C9.Direct

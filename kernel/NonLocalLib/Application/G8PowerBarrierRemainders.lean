module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# G8 · simultaneous bounds through second order
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

structure Budget (β C : ℝ) : Prop where
  pos : 0 < C
  lower : 2*|β|+|β*(β-2)| ≤ C
  bounds : ∀ l m s : ℝ, |l| ≤ 2 → |m| ≤ 4 → 0 < s → s ≤ 1/16 →
    let v := (1 + (2*l*s+m*s^2))^(β/2)-1
    |v| ≤ C*s ∧ |v-s*(β*l)| ≤ C*s^2 ∧ |v-s*(β*l)-s^2/2*curve β l m| ≤ C*s^3

theorem budget (β : ℝ) : ∃ C : ℝ, Budget β C := by
  obtain ⟨U,hU,hu⟩ := cubic β
  let K := U + 2*(|β| + |β*(β-2)|)
  let C := K + 2*|β|+1
  have hk : 0 ≤ K := by unfold K; positivity
  have hk' : K ≤ C := by unfold C; linarith [abs_nonneg β]
  have h0 : U ≤ K := by unfold K; linarith [abs_nonneg β,abs_nonneg (β*(β-2))]
  refine ⟨C,by unfold C; positivity,?_,?_⟩
  · unfold C K
    linarith [abs_nonneg β,abs_nonneg (β*(β-2))]
  intro l m s hl hm hs ht v
  have hc : |curve β l m| ≤ 4*(|β| + |β*(β-2)|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (β*(β-2)),abs_pow]
    linarith only [mul_le_mul_of_nonneg_left hm (abs_nonneg β),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl 2) (abs_nonneg (β*(β-2)))]
  have h3 : |v-s*(β*l)-s^2/2*curve β l m| ≤ U*s^3 := hu l m s hl hm hs ht
  have hs' : s ≤ 1 := by linarith
  have h2 : |v-s*(β*l)| ≤ K*s^2 := by
    have he := abs_sub_abs_le_abs_sub (v-s*(β*l)) (s^2/2*curve β l m)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2/2)] at he
    unfold K
    linarith only [he,h3,mul_le_mul_of_nonneg_left hc (sq_nonneg s),
      mul_le_mul_of_nonneg_left hs' (show 0 ≤ U*s^2 by positivity)]
  refine ⟨?_,h2.trans (by gcongr),h3.trans (mul_le_mul_of_nonneg_right
    (h0.trans hk') (by positivity))⟩
  have he := abs_sub_abs_le_abs_sub v (s*(β*l))
  rw [abs_mul,abs_mul,abs_of_pos hs] at he
  unfold C
  linarith only [he,h2,hs,mul_le_mul_of_nonneg_left hl (show 0 ≤ s*|β| by positivity),
    mul_le_mul_of_nonneg_left hs' (mul_nonneg hk hs.le)]

end NonLocalLib.Application.G8.PowerBarrier

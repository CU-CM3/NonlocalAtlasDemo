module

public import NonLocalLib.Application.H3FifthOrthant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The finite-dimensional renewal count and the inverse subordinator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}


def scaledCount (q : ℝ → ℝ) (N : Ω → ℝ → ℕ) (z : I → ℝ) (c : ℝ) (ω : Ω) (i : I) :=
  (N ω (c*z i) : ℝ)/q c

def shiftedSum (b q : ℝ → ℝ) (T : Ω → ℕ → ℝ) (a : I → ℝ) (c : ℝ) (ω : Ω) (i : I) :=
  b (q c) * T ω (⌊q c*a i⌋₊+1)

omit [MeasurableSpace Ω] [Fintype I] in
theorem count_rect (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 ≤ z i)
    (hc : 0 < c) (hq : 0 < q c) (hb : 0 < b (q c))
    (count : ∀ ω t, 0 ≤ t → ∀ n, n ≤ N ω t ↔ T ω n ≤ t) :
    (scaledCount q N z c ⁻¹' Iic a) =
      {ω | ∀ i, b (q c)*c*z i < shiftedSum b q T a c ω i} := by
  ext ω
  change (∀ i, (N ω (c*z i) : ℝ)/q c ≤ a i) ↔ _
  apply forall_congr'
  intro i
  rw [shiftedSum,mul_assoc,mul_lt_mul_iff_right₀ hb,← not_le,← count _ _ (mul_nonneg hc.le (hz i)),
    not_le,Nat.lt_succ_iff,div_le_iff₀ hq,mul_comm (a i)]
  exact (Nat.le_floor_iff (mul_nonneg hq.le (ha i).le)).symm

-- claim: H3-t3-2@1
/-- Journal p. 629. At any strictly positive vector of count thresholds,
(2.7) at shift one and the clock scaling (3.6) give convergence on the
entire joint closed lower orthant. The inverse is defined by first passage.
Using floor plus one avoids a boundary condition on the inverse law. -/
theorem count_rect_limit (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 ≤ z i)
    (count : ∀ ω t, 0 ≤ t → ∀ n, n ≤ N ω t ↔ T ω n ≤ t)
    (hp : ∀ w, Path (U w))
    (hq : ∀ᶠ c in atTop, 0 < q c) (hb : ∀ᶠ c in atTop, 0 < b (q c))
    (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (law : TendstoInDistribution (shiftedSum b q T a) atTop (fun w i => U w (a i))
      (fun _ => P) Q)
    (hae : ∀ i, ∀ᵐ w ∂Q, U w (a i) ≠ z i) :
    Tendsto (fun c => P (scaledCount q N z c ⁻¹' Iic a)) atTop
      (𝓝 (Q (NonLocalLib.Application.H3.clockVector U z ⁻¹' Iic a))) := by
  have he : (NonLocalLib.Application.H3.clockVector U z ⁻¹' Iic a) =
      {w | ∀ i, z i ≤ U w (a i)} := by
    ext w
    exact forall_congr' fun i => (hp w).inverse_le_iff (ha i).le
  rw [he]
  apply (above_limit hk law hae).congr'
  filter_upwards [eventually_gt_atTop 0,hq,hb] with c hc hq' hb'
  rw [count_rect ha hz hc hq' hb' count]

#print axioms count_rect_limit

end Renewal

end NonLocalLib.Application.H3Fifth

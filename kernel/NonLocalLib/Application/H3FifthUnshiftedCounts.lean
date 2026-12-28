module

public import NonLocalLib.Application.H3FifthShiftOne

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Joint renewal-count limit from the original forward laws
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

variable {J : ℕ → Ω → ℝ} {g : ℝ → ℝ}

open Kinetic
open NonLocalLib.Application.H3 (clockVector)

omit [IsProbabilityMeasure Q] in
theorem diffuse (c : ClockLaw Q U g β) (hr : 0 < r) (z : ℝ) :
    ∀ᵐ w ∂Q, U w r ≠ z := by
  have h₁ : Q.map (fun w => U w 1) {z / rootTime β r} = 0 := by
    rw [c.density]
    exact measure_singleton _
  have hp := scale_pos β hr
  have hm : Measurable (fun w => rootTime β r * U w 1) :=
    measurable_const.mul (c.coordinates 1 one_pos.le)
  rw [Measure.map_apply (c.coordinates 1 one_pos.le) (measurableSet_singleton _)] at h₁
  have he : Q.map (fun w => U w r) {z} = 0 := by
    rw [c.scaling r hr,Measure.map_apply hm (measurableSet_singleton _),← h₁]
    congr 1
    ext w
    simp only [mem_preimage,mem_singleton_iff,eq_div_iff hp.ne',mul_comm]
  rw [Measure.map_apply (c.coordinates r hr.le) (measurableSet_singleton _)] at he
  exact measure_eq_zero_iff_ae_notMem.mp he

-- claim: H3-t3-2@1
/-- Journal p. 629, Theorem 3.2. The count-vector limit follows
from (2.5), equal one-step laws, (2.6), the scalar density of D(1),
the path hypotheses and (3.6)–(3.7). Both the relevant shift in
(2.7) and absence of atoms are now consequences. -/
theorem Forward.counts (h : Forward I P Q b (totals J) U)
    (hm : ∀ j, Measurable (J j)) (hi : ∀ j, P.map (J j) = P.map (J 0))
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (hc : ClockLaw Q U g β) (hz : ∀ i, 0 ≤ z i)
    (count : ∀ ω t, 0 ≤ t → ∀ n, n ≤ N ω t ↔ totals J ω n ≤ t)
    (hn : ∀ t, Measurable (fun ω => N ω t)) :
    TendstoInDistribution (scaledCount q N z) atTop (clockVector U z) (fun _ => P) Q := by
  have hb : ∀ᶠ c in atTop, 0 < b (q c) := by
    filter_upwards [hk.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
      with c h₁ h₂
    exact pos_of_mul_pos_left h₁ h₂.le
  exact joint_count_limit z hz count hn hc.paths hc.coordinates
    (hq.eventually (eventually_gt_atTop 0)) hb hk (fun _ ha => h.shift hm hi hq hk ha)
    (fun _ hr t => diffuse hc hr t)

namespace Forward
#print axioms counts
end Forward

end Renewal

end NonLocalLib.Application.H3Fifth

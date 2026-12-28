module

public import NonLocalLib.Application.H3FifthOrdinary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · From unshifted finite-dimensional limits to the next renewal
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

omit [IsProbabilityMeasure P] in
theorem small_vector (h : ∀ i, TendstoInMeasure P (fun c ω => Y c ω i)
    atTop (fun _ => 0)) : TendstoInMeasure P Y atTop 0 := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  let E (c : ℝ) (i : I) := {ω | ε ≤ ‖Y c ω i‖}
  have hl (i : I) : Tendsto (fun c => P (E c i)) atTop (𝓝 0) := by
    simpa only [E,sub_zero] using (tendstoInMeasure_iff_norm.mp (h i) ε hε)
  have hh : Tendsto (fun c => ∑ i : I, P (E c i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hl i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun c => ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le P (E c))
  intro ω hω
  rw [mem_iUnion]
  by_contra! hn
  change ε ≤ ‖Y c ω - (0 : Ω → I → ℝ) ω‖ at hω
  rw [Pi.zero_apply,sub_zero] at hω
  exact hω.not_gt ((pi_norm_lt_iff hε).mpr fun i => lt_of_not_ge (hn i))

-- claim: H3-t3-2@1
/-- Journal pp. 624–625. Derive the shift-one case of (2.7) on
the scale of (3.6) from the unshifted finite-dimensional law (2.5).
Identically distributed waiting times suffice for the moving extra
increments to vanish; no independence between the selected coordinates
is assumed. -/
theorem Forward.shift (h : Forward I P Q b (totals J) U)
    (hm : ∀ j, Measurable (J j)) (hi : ∀ j, P.map (J j) = P.map (J 0))
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (ha : ∀ i, 0 < a i) :
    TendstoInDistribution (shiftedSum b q (totals J) a) atTop
      (fun w i => U w (a i)) (fun _ => P) Q := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.along hq ha)
  · apply small_vector
    intro i
    have he (c : ℝ) (ω : Ω) :
        shiftedSum b q (totals J) a c ω i - ordinary b (totals J) a (q c) ω i =
          b (q c)*J ⌊q c*a i⌋₊ ω := by
      rw [shiftedSum,ordinary,totals,totals,Finset.sum_range_succ,mul_add,add_sub_cancel_left]
    simp only [Pi.sub_apply,he]
    exact single_wait hm hi (normalizer_small hk) (fun c => ⌊q c*a i⌋₊)
  intro c
  exact (Measurable.of_eval fun i =>
    measurable_const.mul (totals_measurable hm (⌊q c*a i⌋₊ + 1))).aemeasurable

namespace Forward
#print axioms shift
end Forward

end Renewal

end NonLocalLib.Application.H3Fifth

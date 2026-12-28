module

public import NonLocalLib.Application.H3FifthRatio
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Decay of arbitrary long ratios of the normalizing matrices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → E ≃L[ℝ] E} {n m k L M : ℕ} {C : ℝ}


theorem Scale.uniform (h : Scale B L M C) {m n : ℕ} (hm : M ≤ m) (hn : m ≤ n) :
    ‖ratio B n m‖ ≤ C := by
  by_cases hh : n ≤ L*m
  · exact h.short m hm n hn hh
  have hlt : m < L*m := by
    have h₂ := Nat.mul_le_mul_right m h.base
    have hp := h.start
    omega
  have hu := Scale.uniform h (hm.trans hlt.le) (le_of_not_ge hh)
  have hp := h.bound
  exact (ratio_triangle B n (L*m) m).trans
    ((mul_le_mul hu (h.half m hm) (norm_nonneg _) (by linarith)).trans (by linarith))
termination_by n - m
decreasing_by omega

theorem Scale.iterate (h : Scale B L M C) (k : ℕ) (hm : M ≤ m)
    (hn : L^k*m ≤ n) : ‖ratio B n m‖ ≤ C*(1/2:ℝ)^k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at hn
    simpa using h.uniform hm hn
  | succ k ih =>
    rw [pow_succ,mul_assoc] at hn
    have hl : m ≤ L*m := by
      have hL := h.base
      simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ L)
    have hu := ih (hm.trans hl) hn
    rw [pow_succ,← mul_assoc]
    exact (ratio_triangle B n (L*m) m).trans
      (mul_le_mul hu (h.half m hm) (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem finite_bound (B : ℕ → E ≃L[ℝ] E) (M : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m ≤ M, ‖ratio B M m‖ ≤ D := by
  let D := ∑ j ∈ Finset.range (M+1), ‖ratio B M j‖
  have hp : 0 ≤ D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨D+1,by linarith,?_⟩
  intro m hm
  exact (Finset.single_le_sum (f := fun j => ‖ratio B M j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_add_of_nonneg_right zero_le_one)

-- claim: H3-t4-1@1
/-- Journal pp. 630–631. The compact-ratio convergence of the matrix
normalization and decay of its limiting powers yield one uniform ratio
threshold for all nonempty blocks, including bounded block lengths.
The proof factors the noncommuting matrices in order. -/
theorem Regular.small {K : ℝ → E →L[ℝ] E} (h : Regular B K) (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ n m : ℕ, 0 < m → d*m ≤ n → ‖ratio B n m‖ < ε := by
  obtain ⟨L,M,C,hS⟩ := h.scale
  obtain ⟨D,hD,hd⟩ := finite_bound B M
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).const_mul C).mul_const D)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  have hL : 0 < L := by have := hS.base; omega
  have hM := hS.start
  refine ⟨L^k*M,by positivity,?_⟩
  intro n m hm hn
  by_cases hs : M ≤ m
  · have hn' : L^k*m ≤ n := by
      apply le_trans _ hn
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right m hM)
    have hu := hS.iterate k hs hn'
    exact hu.trans_lt ((le_mul_of_one_le_right ((norm_nonneg _).trans hu) hD).trans_lt hk)
  have hn' : L^k*M ≤ n :=
    (by simpa using Nat.mul_le_mul_left (L^k*M) hm : L^k*M ≤ L^k*M*m).trans hn
  have hu := hS.iterate k le_rfl hn'
  exact (ratio_triangle B n M m).trans_lt
    ((mul_le_mul hu (hd m (le_of_not_ge hs)) (norm_nonneg _)
      ((norm_nonneg _).trans hu)).trans_lt hk)

namespace Regular
#print axioms small
end Regular

end Spatial

end NonLocalLib.Application.H3Fifth

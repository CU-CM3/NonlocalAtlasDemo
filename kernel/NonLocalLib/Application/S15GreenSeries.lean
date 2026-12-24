module

public import NonLocalLib.Application.S15GreenSpread
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Absolute convergence of the Green series

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

The same finite block contracts every continuous function of mean zero.
This gives absolute summability in operator norm without a spectral gap
hypothesis or an additional smoothness assumption.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarSpread : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

theorem contraction :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 0 < b ∧ b < 1 ∧
      ∀ f : Field d, average f = 0 → ‖k.iterate N f‖ ≤ (1-b) * ‖f‖ := by
  obtain ⟨N, b, hN, hb, hb', h⟩ := k.uniform_lower
  refine ⟨N, b, hN, hb, hb', ?_⟩
  intro f hf
  refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hb'.le) (norm_nonneg f))).mpr ?_
  intro x
  have hn (t) := abs_le.mp (show |f t| ≤ ‖f‖ from f.norm_coe_le_norm t)
  have hp := h (constant ‖f‖ + f) (fun t => by
    change 0 ≤ ‖f‖ + f t
    linarith [(hn t).1]) x
  have hm := h (constant ‖f‖ - f) (fun t => sub_nonneg.mpr (hn t).2) x
  simp only [map_add, map_sub, average_constant, hf, iterate_constant,
    add_apply, sub_apply, constant_apply] at hp hm
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

def center : Field d →L[ℝ] Field d :=
  ContinuousLinearMap.id ℝ _ - constant.comp average

lemma center_apply (f : Field d) : center f = f - constant (average f) := rfl

@[simp] lemma average_center (f : Field d) : average (center f) = 0 := by
  rw [center_apply, map_sub, average_constant, sub_self]

lemma step_center (f : Field d) : k.step (center f) = center (k.step f) := by
  rw [center_apply, center_apply, map_sub, step_constant, average_step]

def term (n : ℕ) : Field d →L[ℝ] Field d :=
  k.mass⁻¹ • ((k.iterate n).comp center)

lemma term_apply (n : ℕ) (f : Field d) :
    k.term n f = k.mass⁻¹ • k.iterate n (center f) := rfl

@[simp] lemma average_term (n : ℕ) (f : Field d) : average (k.term n f) = 0 := by
  rw [term_apply, map_smul, average_iterate, average_center, smul_zero]

lemma term_add (m n : ℕ) (f : Field d) :
    k.term (m+n) f = k.iterate m (k.term n f) := by
  rw [term_apply, iterate_add, term_apply, map_smul]

lemma term_succ (n : ℕ) (f : Field d) : k.term (n+1) f = k.step (k.term n f) := by
  rw [add_comm, term_add]
  rfl

lemma term_step (n : ℕ) (f : Field d) : k.term n (k.step f) = k.term (n+1) f := by
  rw [term_apply, ← step_center, iterate_step, term_apply]

lemma block_summable {a : ℕ → ℝ} {N : ℕ} {b : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : 0 < b) (h : ∀ n, a (N+n) ≤ (1-b) * a n) : Summable a := by
  refine summable_of_sum_le (show 0 ≤ a from ha)
    (c := (∑ i ∈ Finset.range N, a i) / b) ?_
  intro s
  let m := s.sup id + 1
  have hs : s ⊆ Finset.range m := fun _ hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => ha i)).trans ?_
  have hm : ∑ i ∈ Finset.range m, a i ≤ ∑ i ∈ Finset.range (N+m), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_left _ _)) (fun i _ _ => ha i)
  rw [Finset.sum_range_add a N m] at hm
  have ht : ∑ i ∈ Finset.range m, a (N+i) ≤ (1-b) * ∑ i ∈ Finset.range m, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h i
  rw [le_div_iff₀ hb]
  linarith

theorem absolute : Summable (fun n => ‖k.term n‖) := by
  obtain ⟨N, b, _, hb, hb', h⟩ := k.contraction
  refine block_summable (N := N) (fun n => norm_nonneg (k.term n)) hb ?_
  intro n
  have hs := sub_nonneg.mpr hb'.le
  refine (k.term (N+n)).opNorm_le_bound (mul_nonneg hs (norm_nonneg (k.term n))) ?_
  intro f
  rw [term_add, mul_assoc]
  exact (h _ (k.average_term n f)).trans (mul_le_mul_of_nonneg_left
    ((k.term n).le_opNorm f) hs)

def solve : Field d →L[ℝ] Field d := ∑' n, k.term n

set_option maxHeartbeats 800000 in
lemma sum_terms : HasSum k.term k.solve := by
  have hs : Summable k.term := Summable.of_norm (f := k.term) k.absolute
  exact hs.hasSum

lemma evaluate (f : Field d) : HasSum (fun n => k.term n f) (k.solve f) :=
  k.sum_terms.mapL (ContinuousLinearMap.apply ℝ (Field d) f)

lemma average_solve (f : Field d) : average (k.solve f) = 0 := by
  have h := (k.evaluate f).mapL average
  simpa only [average_term, tsum_zero] using h.tsum_eq.symm

lemma solver_recursion (f : Field d) : k.solve f = k.term 0 f + k.step (k.solve f) := by
  have ht : HasSum (fun n => k.term (n+1) f) (k.step (k.solve f)) := by
    simp only [term_succ]
    exact (k.evaluate f).mapL k.step
  exact (k.evaluate f).tsum_eq.symm.trans
    (((k.evaluate f).summable.tsum_eq_zero_add).trans (congrArg _ ht.tsum_eq))

lemma solve_step (f : Field d) : k.solve (k.step f) = k.step (k.solve f) := by
  have he := k.evaluate (k.step f)
  simp only [term_step, term_succ] at he
  exact he.unique ((k.evaluate f).mapL k.step)

#print axioms absolute
#print axioms solver_recursion

end Kernel
end NonLocalLib.Application.S15.Periodic

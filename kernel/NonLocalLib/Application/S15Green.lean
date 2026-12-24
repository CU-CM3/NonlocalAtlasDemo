module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# S15 · Pairing a periodic Green series with a load

Du, Tao, Tian and Yang, Theorem 4.2, pp. 619–620. The operator T stands
for convolution by the kernel divided by its mass. The two continuous
functionals are evaluation at the pole and spatial averaging, on a
space where those operations make sense.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15Green
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (pole avg : E →L[ℝ] ℝ) (C : ℝ)

/-- Pair the n-th convolution power against a test function, moving
the convolution onto the test by adjointness. -/
def term (n : ℕ) (f : E) := ((pole - avg) (T^[n] f)) / C

theorem partial_pairing {u f : E} (hC : C ≠ 0) (hf : f = C • (u - T u)) (N : ℕ) :
    ∑ n ∈ Finset.range N, term T pole avg C n f =
      (pole - avg) u - (pole - avg) (T^[N] u) := by
  have lin (n : ℕ) : T^[n] f = C • (T^[n] u - T^[n+1] u) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, map_sub]
      simp only [Function.iterate_succ_apply']
  refine Eq.trans ?_ (Finset.sum_range_sub' (fun n => (pole - avg) (T^[n] u)) N)
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [term, lin, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hC, map_sub]

-- claim: S15-result-6@2
/-- Pairing in (4.4) on a mean-zero space. With mass C, normalized
convolution T and f = C(u − Tu), each term implements the centered
point evaluation after the adjoint convolution. The series converges
to u at the pole if the iterates on u decay. No strict contraction
on the entire space is needed. Representing the actual convolution
and proving decay for the chosen kernel remain analytical obligations. -/
theorem green_pairing {u f : E} (hC : 0 < C) (hf : f = C • (u - T u))
    (hz : avg u = 0) (hd : Tendsto (fun n : ℕ => T^[n] u) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, term T pole avg C n f)
      atTop (𝓝 (pole u)) := by
  simp_rw [partial_pairing T pole avg C hC.ne' hf]
  have h := (tendsto_const_nhds (x := (pole - avg) u) (f := atTop)).sub
    (((pole - avg).continuous.tendsto 0).comp hd)
  have he : (pole - avg) u = pole u := by change pole u - avg u = _; rw [hz, sub_zero]
  simpa only [Function.comp_def, map_zero, sub_zero, he] using h

/-- In a norm where the mean-zero convolution contracts, the error
in the N-term approximation has an explicit geometric bound. -/
theorem geometric_remainder {u f : E} (hC : C ≠ 0) (hf : f = C • (u - T u))
    (hz : avg u = 0) {q : ℝ} (hq : 0 ≤ q) (hT : ∀ x, ‖T x‖ ≤ q * ‖x‖) (N : ℕ) :
    |pole u - ∑ n ∈ Finset.range N, term T pole avg C n f| ≤
      ‖pole - avg‖ * (q ^ N * ‖u‖) := by
  have hn : ‖T^[N] u‖ ≤ q ^ N * ‖u‖ := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hT _).trans (mul_le_mul_of_nonneg_left ih hq)
  rw [partial_pairing T pole avg C hC hf]
  have h0 : (pole - avg) u = pole u := by change pole u - avg u = _; rw [hz, sub_zero]
  rw [h0, sub_sub_cancel, ← Real.norm_eq_abs]
  exact ((pole - avg).le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

#print axioms green_pairing
#print axioms geometric_remainder

end NonLocalLib.Application.S15Green

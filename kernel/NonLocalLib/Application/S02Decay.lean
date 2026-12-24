module

public import NonLocalLib.Application.S02Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Uniform Fourier convergence under independent refinement

Use the actual analytic extension of the load or of the solution.
A summable exponential envelope represents the omitted coefficients
in the same L² space as the solution and gives a common constant.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open NonLocalLib.Kernel.Symbol NonLocalLib.Kernel.Spectral

namespace NonLocalLib.Application.S02.Strip

attribute [local instance] period_pos

def geometric (c M : ℝ) (n : ℤ) : ℂ := (Real.exp (-c * |(n:ℝ)|) * M : ℝ)

theorem majorant {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ b : Periodic, HasSum (fun n => geometric c M n • wave n) b := by
  have series : Summable (fun n : ℕ => Real.exp (-c * (n:ℝ)) * M) := by
    have g := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))).mul_right M
    apply g.congr
    intro i
    rw [← Real.exp_natCast_mul, mul_comm (i:ℝ)]
  have norm (n : ℤ) : ‖geometric c M n • wave n‖ = Real.exp (-c * |(n:ℝ)|) * M := by
    rw [norm_smul,orthogonal.1,mul_one,geometric,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.exp (-c * |(n:ℝ)|) * M)]
  apply Summable.of_norm
  simp only [norm]
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_natCast,Int.cast_neg,abs_neg,Nat.abs_cast]
  exact ⟨series,series⟩

variable {ρ : ℝ → ℝ} {u f : Periodic} {s : Finset ℤ} {N δ r : ℝ} {F : ℂ → ℂ}

theorem coeff_le (h : LocalBalance u f) (n : ℤ) : ‖coeff u n‖ ≤ ‖coeff f n‖ := by
  by_cases e : n = 0
  · simp [e,h.mean]
  have a : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs e
  rw [← h.equation, norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ a)

theorem analyticRate (h : LocalBalance u f)
    (ha : Extension u r F ∨ Extension f r F) :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧
    ∀ (N : ℝ) (s : Finset ℤ), (0:ℤ) ∉ s →
    (∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N → n ∈ s) →
    ‖localSolution s (coeff f) - u‖ ≤ Real.exp (-c*N) * B := by
  have hr := ha.elim Extension.pos Extension.pos
  have decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖coeff u n‖ ≤ Real.exp (-r*|(n:ℝ)|) * M := by
    rcases ha with a|a
    · exact a.decay
    obtain ⟨M,hM,b⟩ := a.decay
    exact ⟨M,hM,fun n => (coeff_le h n).trans (b n)⟩
  obtain ⟨M,hM,b⟩ := decay
  obtain ⟨g,hg⟩ := majorant (half_pos hr) hM
  refine ⟨r/2,‖g‖,half_pos hr,norm_nonneg _, fun n s hs cut => ?_⟩
  rw [h.projection hs, norm_sub_rev]
  apply tail_le orthogonal (expansion u) hg s (Real.exp_pos _).le
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    rw [h.mean, norm_zero]
    positivity
  have far : n < |(i:ℝ)| := lt_of_not_ge (fun e => hi (cut i hi0 e))
  apply (b i).trans
  rw [geometric,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ Real.exp (-(r/2)*|(i:ℝ)|)*M),← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hM
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left far.le hr.le])

#print axioms analyticRate

end NonLocalLib.Application.S02.Strip

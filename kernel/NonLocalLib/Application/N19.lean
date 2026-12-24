module

public import NonLocalLib.Kernel.Energy
public import NonLocalLib.Kernel.Grading
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Grading

namespace NonLocalLib.Application.N19

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W V : Submodule ℝ E} {u v w : E}

-- claim: N19-t3-5@1
/-- Theorem 3.5, (3.7)–(3.11), pp. 16–17. A cutoff competitor z and a
half-cylinder gradient tail yield global exponential decay after best
approximation. The densities m and g vanish below Y/2. The cutoff product
rule, Poincaré inequality and spectral tail are inputs. The energy space
contains the zero extensions of the truncated functions. -/
theorem exponentialTail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {m g r : X → ℝ} (hm : Integrable m μ) (hg : Integrable g μ) (hr : Integrable r μ)
    (positive : ∀ᵐ x ∂μ, 0 ≤ m x) {Y P K F eigen : ℝ} (height : 1 ≤ Y)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hF : 0 ≤ F) (gal : Galerkin W u v)
    {z : E} (hz : z ∈ W) (energy : ‖u - z‖ ^ 2 = ∫ x, r x ∂μ)
    (cutoff : ∀ᵐ x ∂μ, r x ≤ 2 * (4 / Y ^ 2 * m x + g x))
    (poincare : (∫ x, m x ∂μ) ≤ P * ∫ x, g x ∂μ)
    (tail : (∫ x, g x ∂μ) ≤ K * Real.exp (-Real.sqrt eigen * Y / 2) * F ^ 2) :
    ‖u - v‖ ≤ Real.sqrt (2 * (4 * P + 1) * K) * Real.exp (-Real.sqrt eigen * Y / 4) * F := by
  have four : 4 / Y ^ 2 ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ height)
  have bound : (∫ x, r x ∂μ) ≤ ∫ x, 2 * (4 * m x + g x) ∂μ := by
    apply integral_mono_ae hr (((hm.const_mul 4).add hg).const_mul 2)
    exact (cutoff.and positive).mono fun x hx => hx.1.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right four hx.2) le_rfl) (by norm_num))
  rw [integral_const_mul, integral_add (hm.const_mul _) hg, integral_const_mul] at bound
  let C := 2 * (4 * P + 1)
  have hC : 0 ≤ C := by unfold C; linarith only [hP]
  have exp_sq : Real.exp (-Real.sqrt eigen * Y / 2) = Real.exp (-Real.sqrt eigen * Y / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have sq_bound : ‖u - z‖ ^ 2 ≤
      (Real.sqrt (C * K) * Real.exp (-Real.sqrt eigen * Y / 4) * F) ^ 2 := by
    rw [energy, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC hK), ← exp_sq]
    refine bound.trans (le_trans (b := C * ∫ x, g x ∂μ) ?_ ?_)
    · unfold C
      linarith only [poincare]
    · exact (mul_le_mul_of_nonneg_left tail hC).trans (le_of_eq (by ring))
  exact (gal.best hz).trans (le_of_sq_le_sq sq_bound
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hF))

#print axioms exponentialTail

-- claim: N19-t4-1@1
/-- Theorem 4.1, (4.6)–(4.7), p. 19. A bounded trace and the nested
Galerkin equations yield the trace bound, an exact orthogonal error split
and the attained best discrete error. Assume the extension by zero is
isometric, and supply the truncation tolerance and the concrete trace. -/
theorem traceAndEnergy (J : E →L[ℝ] H) (trunc : Galerkin W u v)
    (discrete : Galerkin V v w) (nested : V ≤ W)
    {ε F : ℝ} (tail : ‖u - v‖ ≤ ε * F) :
    ‖J u - J w‖ ≤ ‖J‖ * ‖u - w‖ ∧
    ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 ∧
    ‖u - w‖ ≤ ε * F + ⨅ z : V, ‖v - (z : E)‖ := by
  refine ⟨?_, trunc.pythagoras (nested discrete.mem), ?_⟩
  · rw [← map_sub]
    exact J.le_opNorm _
  · rw [← discrete.best_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub u v w).trans (add_le_add tail le_rfl)

#print axioms traceAndEnergy

-- claim: N19-t5-4@1
/-- Theorem 5.4, (5.10), pp. 36–37. Sum the singular vertical derivative
terms with p = γ(1−α) at least three and pass from M layers to the total
number N of cells. Assume the interpolation error splits into a regular
part and layer costs, with the local weighted bounds, cutoff estimate and
mesh cardinality estimate supplied. -/
theorem gradedExtension (gal : Galerkin V u w) {z u₀ : E} (hz : z ∈ V)
    {M n : ℕ} {N Y α γ A B D eigen F G : ℝ} (hM : 0 < M) (hn : 0 < N)
    (hy : 0 ≤ Y) (hb : 0 ≤ B) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (grading : 3 ≤ γ * (1 - α)) (count : N ≤ (D * M) ^ (n + 1))
    (cutoff : ‖u - u₀‖ ≤ A * Real.exp (-Real.sqrt eigen * Y / 4) * F)
    (cost : ℕ → ℝ)
    (split : ‖u₀ - z‖ ^ 2 ≤ (B * Y ^ ((1 - α) / 2) * G / M) ^ 2 +
      ∑ k ∈ Finset.range M, cost k)
    (localBound : ∀ k < M, cost k ≤ (B * Y ^ ((1 - α) / 2) * G) ^ 2 *
      ((k : ℝ) + 1) ^ (γ * (1 - α) - 3) / (M : ℝ) ^ (γ * (1 - α))) :
    ‖u - w‖ ≤ A * Real.exp (-Real.sqrt eigen * Y / 4) * F +
      (2 * B * D) * Y ^ ((1 - α) / 2) * N ^ (-((n : ℝ) + 1)⁻¹) * G := by
  let R := B * Y ^ ((1 - α) / 2) * G
  have pos : 0 ≤ R := mul_nonneg (mul_nonneg hb (Real.rpow_nonneg hy _)) hg
  have m : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have layers := layer_sum hM (sq_nonneg R) grading cost localBound
  have err : ‖u₀ - z‖ ≤ 2 * (R / M) := by
    rw [← div_pow] at layers
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (div_nonneg pos m.le))
    refine split.trans ((add_le_add le_rfl layers).trans ?_)
    change (R / (M : ℝ)) ^ 2 + (R / (M : ℝ)) ^ 2 ≤ _
    nlinarith only [sq_nonneg (R / (M : ℝ))]
  refine (gal.best hz).trans ((norm_sub_le_norm_sub_add_norm_sub u u₀ z).trans
    (add_le_add cutoff (err.trans ?_)))
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (inverse_layers m hn hd count) pos) (by norm_num)).trans
    (le_of_eq ?_)
  unfold R
  ring

#print axioms gradedExtension

-- claim: N19-t7-1@1
/-- Theorem 7.1, p. 43, with the choice of height in Remark 5.5, p. 37.
Balance the two energy contributions at logarithmic height and bound the
trace. The general operator still needs weighted derivative estimates, a
trace theorem and the analogue of (5.10). The height lower multiplier
depends on the decay rate rate. -/
theorem logarithmicTrace (J : E →L[ℝ] H) {N Y L rate s A B F : ℝ} {n : ℕ}
    (hn : 0 < N) (large : 1 ≤ Real.log N) (hy : 0 ≤ Y) (hl : 0 ≤ L) (hs : 0 ≤ s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (lower : ((n : ℝ) + 1)⁻¹ * Real.log N ≤ rate * Y) (upper : Y ≤ L * Real.log N)
    (energy : ‖u - w‖ ≤ A * Real.exp (-rate * Y) * F +
      B * Y ^ s * N ^ (-((n : ℝ) + 1)⁻¹) * F) :
    ‖J u - J w‖ ≤ ‖J‖ * ‖u - w‖ ∧
    ‖u - w‖ ≤ (A + B * L ^ s) * (Real.log N) ^ s * N ^ (-((n : ℝ) + 1)⁻¹) * F := by
  refine ⟨?_, energy.trans (log_balance hn large hy hl hs ha hb hf lower upper)⟩
  rw [← map_sub]
  exact J.le_opNorm _

#print axioms logarithmicTrace

end NonLocalLib.Application.N19

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# H9 · Generating functions of corrected convolutions

Jin, Li and Zhou (2017), PDF pp. 4–5, 9–10, 17 and 20–21.
Use the corrected recurrences extended to all nonnegative indices,
with a zero increment at index zero.
-/

public section
namespace NonLocalLib.Application.H9Generating
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {w : ℕ → ℂ} {W : ℕ → E} {z δ : ℂ} {U : E}

/-- A discrete convolution at index n, with the time-step powers
already absorbed into the weights. -/
noncomputable def conv (w : ℕ → ℂ) (W : ℕ → E) (n : ℕ) :=
  ∑ ij ∈ antidiagonal n, w ij.1 • W ij.2

/-- A coefficientwise product for a complex symbol acting on
a Banach-valued sequence. -/
theorem symbol (hw : HasSum (fun n => z^n * w n) δ)
    (hu : HasSum (fun n => z^n • W n) U)
    (h : Summable (fun ij : ℕ × ℕ => (z^ij.1 * w ij.1) • (z^ij.2 • W ij.2))) :
    HasSum (fun n => z^n • conv w W n) (δ • U) := by
  let F := fun ij : ℕ × ℕ => (z^ij.1 * w ij.1) • (z^ij.2 • W ij.2)
  have hp : HasSum F (δ • U) := hw.smul hu h
  apply (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hp).sigma
  intro n
  have he : z^n • conv w W n = ∑ ij ∈ antidiagonal n, F ij := by
    rw [conv, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    unfold F
    rw [← mem_antidiagonal.mp hij, pow_add, smul_smul, smul_smul, mul_right_comm]
  rw [he, ← sum_finset_coe]
  exact hasSum_fintype _

/-- Transform a constant input switched on at the first grid step,
with a prescribed generating sum a₀ for its starting corrections. -/
theorem corrected {a : ℕ → ℂ} {a₀ : ℂ} (hz : ‖z‖ < 1)
    (ha : HasSum (fun n => z^n * a n) a₀) :
    HasSum (fun n => z^n * ((if n = 0 then 0 else 1) + a n)) (z/(1-z) + a₀) := by
  have h : HasSum (fun n : ℕ => z^n * (if n = 0 then 0 else 1)) (z/(1-z)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [pow_succ, div_eq_mul_inv, mul_comm z] using
      (hasSum_geometric_of_norm_lt_one hz).mul_right z
  simp_rw [mul_add]
  exact h.add ha

-- claim: H9-t2-3@1
/-- Generating-function step of Appendix B. A is applied to the
transformed sequence via the supplied sum hA, allowing unbounded
operators. Y denotes Av+f(0), P the corrected Taylor modes, R
the remainder. The symbol identification, the separate sums of
P and R, convergence assumptions and contour inversion remain
outside this calculation. -/
theorem three_terms {a : ℕ → ℂ} {a₀ : ℂ} {Y AU P₀ R₀ : E}
    {P R AW : ℕ → E} (hz : ‖z‖ < 1)
    (hw : HasSum (fun n => z^n*w n) δ)
    (hu : HasSum (fun n => z^n • W n) U)
    (h : Summable (fun ij : ℕ × ℕ => (z^ij.1 * w ij.1) • (z^ij.2 • W ij.2)))
    (hA : HasSum (fun n => z^n • AW n) AU)
    (ha : HasSum (fun n => z^n * a n) a₀)
    (hp : HasSum (fun n => z^n • P n) P₀)
    (hr : HasSum (fun n => z^n • R n) R₀)
    (step : ∀ n, conv w W n - AW n =
      ((if n = 0 then (0:ℂ) else 1) + a n) • Y + P n + R n) :
    δ • U - AU = (z/(1-z) + a₀) • Y + P₀ + R₀ := by
  have left := (symbol hw hu h).sub hA
  have right := (((corrected hz ha).smul_const Y).add hp).add hr
  refine left.unique ?_
  simp_rw [← smul_sub, step, smul_add, smul_smul]
  exact right

#print axioms three_terms

-- claim: H9-t3-3@1
/-- Extra velocity and differentiated remainder in Appendix D.
Here Y = Av, Z = Ab, P collects the differentiated Taylor terms
and their starting corrections, and b is the first-order BDF
weight sequence. Derive the nτ velocity transform and the factor
on the primitive remainder. Analytic continuation, Condition 3.1
and contour inversion are not established here. -/
theorem four_terms {a c b : ℕ → ℂ} {a₀ c₀ τ η : ℂ} {Y Z AU P₀ R₀ : E}
    {P R AW : ℕ → E} (hz : ‖z‖ < 1)
    (hw : HasSum (fun n => z^n*w n) δ)
    (hu : HasSum (fun n => z^n • W n) U)
    (h : Summable (fun ij : ℕ × ℕ => (z^ij.1 * w ij.1) • (z^ij.2 • W ij.2)))
    (hA : HasSum (fun n => z^n • AW n) AU)
    (ha : HasSum (fun n => z^n * a n) a₀)
    (hc : HasSum (fun n => z^n * c n) c₀)
    (hp : HasSum (fun n => z^n • P n) P₀)
    (hb : HasSum (fun n => z^n*b n) η)
    (hr : HasSum (fun n => z^n • R n) R₀)
    (hs : Summable (fun ij : ℕ × ℕ => (z^ij.1 * b ij.1) • (z^ij.2 • R ij.2)))
    (step : ∀ n, conv w W n - AW n =
      ((if n = 0 then (0:ℂ) else 1) + a n) • Y + (τ * (n + c n)) • Z + P n + conv b R n) :
    δ • U - AU = (z/(1-z) + a₀) • Y +
      (τ * (z/(1-z)^2 + c₀)) • Z + P₀ + η • R₀ := by
  have hn : HasSum (fun n : ℕ => z^n * n) (z/(1-z)^2) := by
    simpa [mul_comm] using hasSum_coe_mul_geometric_of_norm_lt_one hz
  have ht : HasSum (fun n : ℕ => z^n * (τ * (n + c n))) (τ * (z/(1-z)^2 + c₀)) := by
    convert (hn.add hc).mul_left τ using 1
    funext n
    ring
  have left := (symbol hw hu h).sub hA
  have right := ((((corrected hz ha).smul_const Y).add (ht.smul_const Z)).add hp).add
    (symbol hb hr hs)
  refine left.unique ?_
  simp_rw [← smul_sub, step, smul_add, smul_smul]
  exact right

#print axioms four_terms

end NonLocalLib.Application.H9Generating

module

public import NonLocalLib.Application.L1
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L1 · The correction budget after the first stage

You et al., arXiv:2005.10076v1, §4. Work in the constrained
degree-of-freedom space. An exact generalized eigenbasis is the input,
not the optimizer's output.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L1Budget
open Module

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E]

theorem spectralSum (e : Basis ι ℝ E) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (a : ι → ℝ) (ha : ∀ i j, A (e i) (e j) = if i = j then a i else 0) (v : E) :
    A v v = ∑ i, a i * (e.repr v i)^2 := by
  have row (i : ι) : A (e i) v = e.repr v i * a i := by
    calc
      _ = A (e i) (∑ j, e.repr v j • e j) := by rw [e.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, ha]
        simp
  calc
    _ = A (∑ i, e.repr v i • e i) v := by rw [e.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, row]
      apply Finset.sum_congr rfl
      intro i _
      ring

-- claim: L1-result-3@1
/-- Equations (4.2)–(4.4). With positive definite mass M, an
M-orthonormal generalized eigenbasis and a least positive eigenvalue,
prove the Rayleigh minimum giving 1/κ, and characterize exact slack
feasibility of a proposed second-stage correction. This does not infer
feasibility from a numerical stopping rule or convergence of Adam. -/
theorem fixedBudget (e : Basis ι ℝ E) (M S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (a : ι → ℝ) (i₀ : ι) (hpos : 0 < a i₀) (hmin : ∀ i, a i₀ ≤ a i)
    (hM : ∀ v, v ≠ 0 → 0 < M v v) (hn : ∀ i j, M (e i) (e j) = if i=j then 1 else 0)
    (he : ∀ i v, S (e i) v = a i * M (e i) v) (N : ℝ) :
    (∀ v, v ≠ 0 → a i₀ ≤ S v v / M v v) ∧
    (∃ v, v ≠ 0 ∧ S v v / M v v = a i₀) ∧
    (N ≤ 1 / (2 * (a i₀)⁻¹) ↔ ∃ θ : ℝ, a i₀ / 2 - N - θ^2 = 0) := by
  have diag (i j : ι) : S (e i) (e j) = if i=j then a i else 0 := by
    rw [he, hn]
    split <;> simp
  refine ⟨fun v hv => ?_, ⟨e i₀, e.ne_zero i₀, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (hM v hv), spectralSum e M (fun _ => 1) hn,
      spectralSum e S a diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  · simp [he, hn]
  · rw [show 1/(2*(a i₀)⁻¹) = a i₀ / 2 by field_simp]
    constructor
    · intro h
      exact ⟨√(a i₀ / 2 - N), sub_eq_zero.mpr (Real.sq_sqrt (sub_nonneg.mpr h)).symm⟩
    · rintro ⟨θ, hθ⟩
      linarith only [hθ, sq_nonneg θ]
#print axioms fixedBudget

end NonLocalLib.Application.L1Budget

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two matrix estimates motivated by the archived N11 statements

The current PDF download has a different fingerprint. Both results
are independent models. Mesh-dependent inputs are kept explicit.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Set

namespace NonLocalLib.Application.N11

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem rayleigh (B : Module.End ℝ E) {a b : ℝ}
    (lo : ∀ v, a * ‖v‖ ^ 2 ≤ ⟪B v, v⟫)
    (hi : ∀ v, ⟪B v, v⟫ ≤ b * ‖v‖ ^ 2) :
    spectrum ℝ B ⊆ Icc a b := by
  intro z hz
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  have pos := sq_pos_of_pos (norm_pos_iff.mpr hv.2)
  have eq : ⟪B v, v⟫ = z * ‖v‖ ^ 2 := by
    rw [hv.apply_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact ⟨le_of_mul_le_mul_right ((lo v).trans_eq eq) pos,
    le_of_mul_le_mul_right (eq.symm.trans_le (hi v)) pos⟩

/-- Apply the inverse square root on each side of the stiffness map. -/
def scaled (A : Module.End ℝ E) (D : E ≃ₗ[ℝ] E) : Module.End ℝ E :=
  D.symm.toLinearMap.comp (A.comp D.symm.toLinearMap)

-- claim: N11-t5@1
/-- Archived-statement model of Theorem 5. Derive both real spectral
inclusions by symmetric inverse scaling and nonzero eigenvector tests.
Here D is the square root of the diagonal. The relative energy bounds,
diagonal mesh estimates and their uniform constants are assumptions.
The original manuscript fingerprint has not been independently matched. -/
theorem scaling (A : Module.End ℝ E) (D : E ≃ₗ[ℝ] E)
    (symmetric : ∀ v w, ⟪D.symm v, w⟫ = ⟪v, D.symm w⟫)
    (d n : ℕ) (s c C hmin h : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (diagonal : ∀ v : E, ‖D v‖ ^ 2 ∈
      Icc (hmin ^ ((d : ℝ) - 2 * s) * ‖v‖ ^ 2) (h ^ ((d : ℝ) - 2 * s) * ‖v‖ ^ 2))
    (energy : ∀ v : E, ⟪A v, v⟫ ∈
      Icc (c * (n : ℝ) ^ (-2 * s / d) * ‖D v‖ ^ 2) (C * ‖D v‖ ^ 2)) :
    spectrum ℝ A ⊆ Icc (c * (n : ℝ) ^ (-2 * s / d) * hmin ^ ((d : ℝ) - 2 * s))
      (C * h ^ ((d : ℝ) - 2 * s)) ∧
    spectrum ℝ (scaled A D) ⊆ Icc (c * (n : ℝ) ^ (-2 * s / d)) C := by
  constructor
  · apply rayleigh
    · intro v
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (diagonal v).1 (by positivity)).trans (energy v).1
    · intro v
      rw [mul_assoc]
      exact (energy v).2.trans (mul_le_mul_of_nonneg_left (diagonal v).2 hC)
  · have eq (v : E) : ⟪scaled A D v, v⟫ = ⟪A (D.symm v), D.symm v⟫ :=
      symmetric _ _
    apply rayleigh
    · intro v
      rw [eq]
      simpa only [D.apply_symm_apply] using (energy (D.symm v)).1
    · intro v
      rw [eq]
      simpa only [D.apply_symm_apply] using (energy (D.symm v)).2

end Spectrum

section Error

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A weighted row and column bound controls a rectangular pairing. -/
theorem schur (w : ι → κ → ℝ) (m : ι → ℝ) (p : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) {R U V : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (row : ∀ i, (∑ j, |w i j|) ≤ R * m i)
    (col : ∀ j, (∑ i, |w i j|) ≤ R * p j)
    (left : (∑ i, m i * u i ^ 2) ≤ U ^ 2) (right : (∑ j, p j * v j ^ 2) ≤ V ^ 2) :
    |∑ i, ∑ j, w i j * u i * v j| ≤ R * U * V := by
  let f (z : ι × κ) := Real.sqrt |w z.1 z.2| * |u z.1|
  let g (z : ι × κ) := Real.sqrt |w z.1 z.2| * |v z.2|
  have l : (∑ z, f z ^ 2) ≤ R * U ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left left hR)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [f, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  have r : (∑ z, g z ^ 2) ≤ R * V ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left right hR)
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [g, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)
  have bound : (∑ z, f z * g z) ^ 2 ≤ (R * U * V) ^ 2 := by
    apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    exact (mul_le_mul l r (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
      (by ring)
  apply le_trans _ ((le_abs_self _).trans (abs_le_of_sq_le_sq bound (by positivity)))
  rw [Fintype.sum_prod_type]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp only [f, g, abs_mul]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (abs_nonneg _), mul_assoc]

-- claim: N11-t10@1
/-- Archived-statement model of Theorem 10. Sum four signed quadrature
error matrices using weighted row and column estimates and discrete
Cauchy–Schwarz. The four pair decompositions, mesh weights controlling
L² norms, and the pairwise quadrature estimates that imply those row
and column bounds remain external. The source digest is unmatched. -/
theorem four_errors (w : Fin 4 → ι → κ → ℝ) (m : ι → ℝ) (p : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (R : Fin 4 → ℝ) {U V : ℝ}
    (hR : ∀ k, 0 ≤ R k) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (row : ∀ k i, (∑ j, |w k i j|) ≤ R k * m i)
    (col : ∀ k j, (∑ i, |w k i j|) ≤ R k * p j)
    (left : (∑ i, m i * u i ^ 2) ≤ U ^ 2) (right : (∑ j, p j * v j ^ 2) ≤ V ^ 2) :
    |∑ k, ∑ i, ∑ j, w k i j * u i * v j| ≤ (∑ k, R k) * U * V := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    schur (w k) m p u v (hR k) hU hV (row k) (col k) left right)

end Error

#print axioms scaling
#print axioms four_errors

end NonLocalLib.Application.N11

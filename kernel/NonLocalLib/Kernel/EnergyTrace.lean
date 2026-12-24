module

public import NonLocalLib.Kernel.Energy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Galerkin traces

With the weak form as the energy inner product, the extension with
boundary load q is the Hilbert adjoint of the trace applied to q.
Orthogonal projection then yields a discrete extension, its weak
equation, symmetry of its trace and a duality error bound.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Energy

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {V : Submodule ℝ E}

variable (J : E →L[ℝ] H)

theorem Galerkin.trace_error {u v : E} (gal : Galerkin V u v)
    {A B : ℝ} (hB : 0 ≤ B) (primal : ∃ z ∈ V, ‖u - z‖ ≤ A)
    (dual : ∀ y, ∃ t ∈ V, ‖J.adjoint y - t‖ ≤ B * ‖y‖) :
    ‖J u - J v‖ ≤ A * B := by
  rw [← map_sub]
  let y := J (u - v)
  change ‖y‖ ≤ A * B
  obtain ⟨z, hz, bound⟩ := primal
  have h := (gal.best hz).trans bound
  have ha := (norm_nonneg _).trans h
  by_cases zero : ‖y‖ = 0
  · exact zero.trans_le (mul_nonneg ha hB)
  obtain ⟨t, ht, err⟩ := dual y
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  calc
    ‖y‖ * ‖y‖ = ⟪u - v, J.adjoint y - t⟫ := by
      rw [inner_sub_right, gal.orthogonal t ht, sub_zero, J.adjoint_inner_right,
        ← pow_two, ← real_inner_self_eq_norm_sq]
    _ ≤ ‖u - v‖ * ‖J.adjoint y - t‖ := real_inner_le_norm _ _
    _ ≤ A * (B * ‖y‖) := mul_le_mul h err (norm_nonneg _) ha
    _ = A * B * ‖y‖ := (mul_assoc _ _ _).symm

variable [V.HasOrthogonalProjection]

def extension (J : E →L[ℝ] H) (V : Submodule ℝ E) [V.HasOrthogonalProjection] :
    H →L[ℝ] E := V.starProjection.comp J.adjoint

theorem extension_mem (V : Submodule ℝ E) [V.HasOrthogonalProjection] (q : H) :
    extension J V q ∈ V := V.starProjection_apply_mem _

theorem extension_weak (q : H) (v : E) (hv : v ∈ V) :
    ⟪extension J V q, v⟫ = ⟪q, J v⟫ := by
  have h := (projected V (J.adjoint q)).orthogonal v hv
  rw [inner_sub_left, J.adjoint_inner_left, sub_eq_zero] at h
  exact h.symm

theorem extension_symmetric (V : Submodule ℝ E) [V.HasOrthogonalProjection] :
    (J.comp (extension J V)).IsSymmetric := by
  intro q r
  change ⟪J (extension J V q), r⟫ = ⟪q, J (extension J V r)⟫
  rw [real_inner_comm r, ← extension_weak J r _ (extension_mem J V q),
    ← extension_weak J q _ (extension_mem J V r), real_inner_comm]

end NonLocalLib.Kernel.Energy

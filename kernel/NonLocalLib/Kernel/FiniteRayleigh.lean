module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attained upper and lower Rayleigh bounds over the real numbers

On a nontrivial finite-dimensional space a symmetric map has two real
spectral values controlling all test vectors. This also identifies when
the supremum of the spectral ratios is attained.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.FiniteRayleigh

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {A : Module.End ℝ E}

def quotient (A : Module.End ℝ E) (x : {x : E // x ≠ 0}) : ℝ :=
  ⟪A x,x.val⟫ / ‖x.val‖^2

theorem quotient_bound (A : Module.End ℝ E) (x : {x : E // x ≠ 0}) :
    |quotient A x| ≤ ‖(LinearMap.toContinuousLinearMap A)‖ := by
  have hp := norm_pos_iff.mpr x.property
  rw [quotient,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((LinearMap.toContinuousLinearMap A).le_opNorm x.val) hp.le

/-- The endpoints lie in the spectrum and bound every quadratic test. -/
theorem attained [Nontrivial E] (h : A.IsSymmetric) :
    ∃ a ∈ spectrum ℝ A, ∃ b ∈ spectrum ℝ A, ∀ v : E,
      a * ‖v‖^2 ≤ ⟪A v,v⟫ ∧ ⟪A v,v⟫ ≤ b * ‖v‖^2 := by
  have hl : BddBelow (Set.range (quotient A)) := by
    refine ⟨-‖(LinearMap.toContinuousLinearMap A)‖,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_le.mp (quotient_bound A x)).1
  have hu : BddAbove (Set.range (quotient A)) := by
    refine ⟨‖(LinearMap.toContinuousLinearMap A)‖,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_le.mp (quotient_bound A x)).2
  refine ⟨⨅ x, quotient A x,?_,⨆ x, quotient A x,?_,?_⟩
  · exact h.hasEigenvalue_iInf_of_finiteDimensional.mem_spectrum
  · exact h.hasEigenvalue_iSup_of_finiteDimensional.mem_spectrum
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact ⟨(le_div_iff₀ hp).mp (ciInf_le hl ⟨v,hv⟩),
    (div_le_iff₀ hp).mp (le_ciSup hu ⟨v,hv⟩)⟩

theorem contains {a b : ℝ}
    (h : ∀ v : E, a * ‖v‖^2 ≤ ⟪A v,v⟫ ∧ ⟪A v,v⟫ ≤ b * ‖v‖^2) :
    spectrum ℝ A ⊆ Icc a b := by
  intro μ hμ
  obtain ⟨v,hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hμ).exists_hasEigenvector
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hv.2)
  have he := h v
  rw [hv.apply_eq_smul,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  exact ⟨le_of_mul_le_mul_right he.1 hp,le_of_mul_le_mul_right he.2 hp⟩

#print axioms attained
#print axioms contains

end NonLocalLib.Kernel.FiniteRayleigh

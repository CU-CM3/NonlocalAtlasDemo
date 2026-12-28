module

public import NonLocalLib.Application.I6GradedEmbedding
public import NonLocalLib.Application.I6Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Which data must the trace estimate cover?

A weak solution of the ordinary elliptic problem with an L² load
can always be presented as a fractional solution with data of
order 1-s. No H² regularity of the weak solution is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Base
open NonLocalLib.Kernel.Extension Set
open NonLocalLib.Application.N19.Spectral
open scoped RealInnerProductSpace
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : Base H F) {s : ℝ}

-- claim: I6-t5-3@1
/-- For (5.9) the class of states includes every weak inverse image
of an ordinary L² load. Construct the fractional right-hand side
and control its norm by the spectral gap alone. -/
theorem weak_as_fractional (hs : s ∈ Ioo (0:ℝ) 1) {v : F} {g : H}
    (solve : ∀ w, ⟪v,w⟫ = ⟪g,B.inc w⟫) :
    ∃ r : H, fractional B.basis B.e s r (B.inc v) ∧
      B.sob (1-s) r (B.embed (1-s)*‖g‖) := by
  have ht := sub_pos.mpr hs.2
  have low (i : ℕ) := Real.rpow_le_rpow (sq_nonneg B.c) (B.low i) ht.le
  obtain ⟨S,_,_,c⟩ := diagonal_inverse B.basis (fun i => B.e i ^ (1-s))
    (Real.rpow_pos_of_pos (sq_pos_of_pos B.pos) _) low
  have hv (i : ℕ) : ⟪B.basis i,B.inc v⟫ = ⟪B.basis i,g⟫ / B.e i := by
    rw [eq_div_iff (B.e_pos i).ne',mul_comm,← B.weak,real_inner_comm,
      solve,B.image,real_inner_comm]
  have r : B.sob (1-s) (S g) (B.embed (1-s)*‖g‖) := by
    apply (B.at_zero g).transfer _ (B.embed_pos _).le
    intro i
    rw [c,B.embed_sq,Real.rpow_zero,one_mul,Real.rpow_neg (sq_nonneg _)]
    have p := Real.rpow_pos_of_pos (B.e_pos i) (1-s)
    have t := inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos B.pos) _) (low i)
    refine le_trans (b := ((B.e i)^(1-s))⁻¹ * ⟪B.basis i,g⟫^2) ?_
      (mul_le_mul_of_nonneg_right t (sq_nonneg _))
    exact le_of_eq (by field_simp)
  refine ⟨S g,?_,r⟩
  have neg : NonLocalLib.Kernel.Extension.Finite (-s) B.e (coord B.basis (S g)) := by
    have e := r.embed_le (show -s ≤ 1-s by linarith)
    exact summable_of_sum_le (fun i => mul_nonneg (Real.rpow_nonneg (B.e_pos i).le _) (sq_nonneg _)) e.2
  have eq : coord B.basis (B.inc v) = NonLocalLib.Kernel.Extension.inverse s B.e (coord B.basis (S g)) := by
    funext i
    change ⟪B.basis i,B.inc v⟫ = ⟪B.basis i,S g⟫ / B.e i ^ s
    rw [hv,c,div_div,← Real.rpow_add (B.e_pos i),sub_add_cancel,Real.rpow_one]
  rw [fractional,eq]
  exact ⟨inverse_finite _ B.e_pos neg,inverse_action _ B.e_pos _⟩

#print axioms weak_as_fractional
end NonLocalLib.Application.I6.Graded.Base

module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Taylor bounds for nonlocal diffusion

The same one-sided estimate handles truncated interactions at a coupling
surface and centered interactions in the full domain. No moment of order
zero or one enters the centered estimate.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace NonLocalLib.Kernel.Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {M : ℝ}

/-- The Hessian evaluated twice on the same displacement. -/
def quad (v : E → ℝ) (x z : E) := iteratedFDeriv ℝ 2 v x (fun _ => z)

theorem quad_smul (v : E → ℝ) (x z : E) (s : ℝ) :
    quad v x (s • z) = s ^ 2 * quad v x z := by
  simp only [quad, iteratedFDeriv_two_apply, map_smul, smul_eq_mul]
  rw [sq, mul_assoc]
  rfl

theorem quad_bound (v : E → ℝ) (x z : E) :
    |quad v x z| ≤ ‖iteratedFDeriv ℝ 2 v x‖ * ‖z‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, quad] using
      (iteratedFDeriv ℝ 2 v x).le_opNorm (fun _ => z)

/-- One-sided expansion with a uniform bound on the third derivative.
A coarse estimate of the integral remainder suffices for the limit. -/
theorem remainder (hv : ContDiff ℝ 3 v) (bound : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M)
    (x z : E) :
    |v (x + z) - v x - fderiv ℝ v x z - quad v x z / 2| ≤ M / 2 * ‖z‖ ^ 3 := by
  let g (t : ℝ) := (1 - t) ^ 2 • iteratedFDeriv ℝ 3 v (x + t • z) (fun _ => z)
  have estimate (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖g t‖ ≤ M * ‖z‖ ^ 3 := by
    rw [uIoc_of_le zero_le_one] at ht
    have wt : ‖(1 - t) ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le)
    dsimp only [g]
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) wt).trans ?_
    apply le_trans ((iteratedFDeriv ℝ 3 v (x + t • z)).le_opNorm _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (bound (x + t • z)) (pow_nonneg (norm_nonneg z) 3)
  have int := intervalIntegral.norm_integral_le_of_norm_le_const estimate
  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at int
  have formula := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := v) (x := x) (y := z) (n := 2) (fun _ _ => hv.contDiffAt)
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, smul_eq_mul] at formula
  have equality : v (x + z) - v x - fderiv ℝ v x z - quad v x z / 2 =
      (∫ t in (0 : ℝ)..1, g t) / 2 := by
    unfold quad g
    simp only [smul_eq_mul]
    linarith only [formula]
  rw [equality, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [int]

/-- A centered, signed difference, scaled to converge to minus the Hessian. -/
def difference (v : E → ℝ) (x : E) (h : ℝ) (z : E) :=
  (2 * v x - v (x + h • z) - v (x - h • z)) / h ^ 2

theorem centered (hv : ContDiff ℝ 3 v) (bound : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M)
    {h : ℝ} (hh : 0 < h) (x z : E) :
    |difference v x h z + quad v x z| ≤ M * h * ‖z‖ ^ 3 := by
  have plus := remainder hv bound x (h • z)
  have minus := remainder hv bound x ((-h) • z)
  rw [quad_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at plus
  rw [quad_smul, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hh,
    neg_smul, ← sub_eq_add_neg, map_neg, neg_sq] at minus
  rw [difference, div_add' _ _ _ (sq_pos_of_pos hh).ne', abs_div,
    abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  rcases abs_le.mp plus with ⟨p₁, p₂⟩
  rcases abs_le.mp minus with ⟨m₁, m₂⟩
  exact abs_le.mpr ⟨by linarith only [p₂, m₂], by linarith only [p₁, m₁]⟩

end NonLocalLib.Kernel.Directional

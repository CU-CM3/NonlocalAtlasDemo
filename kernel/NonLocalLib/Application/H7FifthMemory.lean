module

public import NonLocalLib.Application.H7FifthEvolution
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Positivity and a finite memory-tail bound for the L1 history
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7Continue
open Real Filter Topology Set
open scoped RealInnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {α τ t s r p C D : ℝ} {n k m : ℕ}
  {A : E →ₗ[ℝ] E} {w x y : E} {U : ℕ → E}

open Finset

theorem weight_pos (ha : 0 < α) (ha' : α < 1) (j : ℕ) : 0 < b α j := by
  apply (mul_pos_iff_of_pos_left (Gamma_pos_of_pos (sub_pos.mpr ha'))).mp
  rw [mass_b ha']
  exact pos_W ha ha' _

theorem weight_anti (ha : 0 < α) (ha' : α < 1) : Antitone (b α) := by
  intro n m h
  apply (mul_le_mul_iff_right₀ (Gamma_pos_of_pos (sub_pos.mpr ha'))).mp
  rw [mass_b ha',mass_b ha']
  exact anti_W ha ha' h

theorem weight_limit (ha : 0 < α) (ha' : α < 1) : Tendsto (b α) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.rpow_const
    (Or.inr ha.le)
  rw [Pi.inv_def,Real.zero_rpow ha.ne'] at h
  have hh := h.div_const (Gamma (1-α))
  rw [zero_div] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun j => (weight_pos ha ha' j).le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (Gamma_pos_of_pos (sub_pos.mpr ha')),mul_comm,mass_b ha',
    Real.inv_rpow (Nat.cast_nonneg n),← Real.rpow_neg (Nat.cast_nonneg n)]
  exact upper_W ha ha' hn

theorem history_difference (α : ℝ) (U : ℕ → E) (x : E) (n : ℕ) :
    history α U n - b α 0 • x = history α (fun j => U j - x) n := by
  rw [← history_constant α x n,history,history,history]
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

theorem history_bound (ha : 0 < α) (ha' : α < 1) (h : ∀ j < n, ‖U j‖ ≤ C)
    (hn : 0 < n) : ‖history α U n‖ ≤ b α 0*C := by
  have anti := weight_anti ha ha'
  rw [history]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ b α n*C + ∑ i ∈ range n, (b α i-b α (i+1))*C := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos ha ha' _)]
        exact mul_le_mul_of_nonneg_left (h 0 hn) (weight_pos ha ha' _).le
      · apply (norm_sum_le _ _).trans
        refine sum_le_sum fun i _ => ?_
        have h₀ := sub_nonneg.mpr (anti (Nat.le_succ i))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
        exact mul_le_mul_of_nonneg_left (h _ (by omega)) h₀
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub',← add_mul,add_sub_cancel]

#print axioms history_bound
#print axioms weight_limit

end NonLocalLib.Application.H7.Fifth

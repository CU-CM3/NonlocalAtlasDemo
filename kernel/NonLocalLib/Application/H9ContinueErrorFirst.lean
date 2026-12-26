module

public import NonLocalLib.Application.H9ContinueErrorExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Exact zero-index coefficients for shifted data

At the first active node the inverse is evaluated at δτ(0)^α.
The CFL alternative is unnecessary here because δ(0) is positive.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

variable {ξ : ℝ}

def firstImpulse (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) :=
  ((τ:ℂ)^k * shiftedMoment k ξ 0) • response k τ α (inverseAt M) 0

def firstWave (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) :=
  symbol k τ 0 • firstImpulse M k α τ ξ

theorem shifted_initial (hk : 1 ≤ k) (ξ : ℝ) :
    shiftedMoment k ξ 0 = (ξ:ℂ)^(k-1) / ((k-1).factorial:ℂ) := by
  unfold shiftedMoment
  rw [Finset.sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
  · simp [moment]
  · intro i hi hn
    have hi' := mem_range.mp hi
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k-1-i ≠ 0 by omega)
    simp [hj,moment]

theorem first_forcing (hk : 1 ≤ k) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    ‖shiftedMoment k ξ 0‖ ≤ 1 := by
  rw [shifted_initial hk]
  refine (factorial_ratio _ _).trans ?_
  rw [norm_pow,Complex.norm_of_nonneg hξ.1]
  exact pow_le_one₀ hξ.1 hξ.2

theorem bdf_at_zero (hk : 1 ≤ k) : 0 < (bdf k 0).re := by
  simpa using bdf_real hk zero_lt_one

theorem first_resolvent (hk : 1 ≤ k) (ha : 0 < α) (ha' : α < 2) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ →
      ‖response k τ α (inverseAt M) 0‖ ≤ C * τ^α := by
  have hn : bdf k 0 ≠ 0 := fun h => by simpa [h] using bdf_at_zero hk
  have hp := power_right hn (bdf_at_zero hk).le ha ha'
  obtain ⟨C,hC,h⟩ := hm.compact (isCompact_singleton (x := (bdf k 0)^(α:ℂ)))
    (singleton_subset_iff.mpr hp)
  have hB := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) α
  refine ⟨C / ‖bdf k 0‖^α,div_pos hC hB,fun τ ht => ?_⟩
  have hs : fractional k τ α 0 = ((τ⁻¹ ^ α : ℝ):ℂ) * (bdf k 0)^(α:ℂ) := by
    rw [fractional,symbol,← ofReal_inv,ofReal_mul_cpow (inv_pos.mpr ht).le,
      ofReal_cpow (inv_pos.mpr ht).le]
  have hi := (h _ (mem_singleton _) _ (Real.rpow_pos_of_pos (inv_pos.mpr ht) α)).2
  rw [← hs] at hi
  change ‖response k τ α (inverseAt M) 0‖ * ‖fractional k τ α 0‖ ≤ C at hi
  have he : ‖fractional k τ α 0‖ = ‖bdf k 0‖^α / τ^α := by
    rw [hs,Complex.norm_mul,Complex.norm_of_nonneg (Real.rpow_pos_of_pos (inv_pos.mpr ht) α).le,
      norm_cpow_real,Real.inv_rpow ht.le,div_eq_inv_mul]
  rw [he,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos ht _)] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hB]
  exact hi

theorem first_bound (hk : 1 ≤ k) (ha : 0 < α) (ha' : α < 2) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ξ : ℝ, 0 < τ → ξ ∈ Icc (0:ℝ) 1 →
      ‖(τ:ℂ)⁻¹ • firstImpulse M k α τ ξ‖ ≤ C * τ^k * τ^(α-1) ∧
      ‖(τ:ℂ)⁻¹ • firstWave M k α τ ξ‖ ≤ C * τ^k * τ^(α-2) := by
  obtain ⟨C,hC,h⟩ := first_resolvent hk ha ha' hm
  let B := max 1 ‖bdf k 0‖
  have hB : 0 < B := lt_max_of_lt_left zero_lt_one
  refine ⟨B*C,mul_pos hB hC,fun τ ξ ht hξ => ?_⟩
  have hp : ‖(τ:ℂ)⁻¹ • firstImpulse M k α τ ξ‖ ≤ C * τ^k * τ^(α-1) := by
    rw [firstImpulse,norm_smul,norm_inv,Complex.norm_of_nonneg ht.le,norm_smul,
      Complex.norm_mul,norm_pow,Complex.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_of_le_one_right (pow_nonneg ht.le k) (first_forcing hk hξ)) (h _ ht)
      (norm_nonneg _) (pow_nonneg ht.le _)) (inv_pos.mpr ht).le).trans_eq ?_
    rw [Real.rpow_sub ht,Real.rpow_one]
    ring
  constructor
  · exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC.le (le_max_left _ _)) (pow_nonneg ht.le _)) (by positivity))
  · rw [firstWave,smul_comm,norm_smul,symbol,Complex.norm_mul,norm_inv,Complex.norm_of_nonneg ht.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.mpr ht).le)
      hp (norm_nonneg _) (mul_pos (inv_pos.mpr ht) hB).le).trans_eq ?_
    rw [Real.rpow_sub ht,Real.rpow_one,Real.rpow_sub ht,Real.rpow_two]
    unfold B
    ring

#print axioms first_bound

end NonLocalLib.Application.H9Continue

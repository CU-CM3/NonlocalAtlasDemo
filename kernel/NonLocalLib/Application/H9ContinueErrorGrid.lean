module

public import NonLocalLib.Application.H9ContinueErrorSample
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Exact coefficients of all shifted polynomial impulses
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

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

variable {ξ T : ℝ}

def shiftedSamples (k : ℕ) (ξ : ℝ) (j : ℕ) :=
  ((ξ:ℂ)+j)^(k-1) / ((k-1).factorial:ℂ)

theorem divided_binomial (a b : ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1), a^i / (i.factorial:ℂ) * (b^(n-i) / ((n-i).factorial:ℂ))) =
    (a+b)^n / (n.factorial:ℂ) := by
  rw [add_pow,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have h : (n.choose i:ℂ) * (i.factorial:ℂ) * ((n-i).factorial:ℂ) = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have hf (m : ℕ) : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hf]
  rw [← h]
  ring

theorem shifted_samples (hk : 1 ≤ k) (ξ : ℝ) :
    Samples (shiftedMoment k ξ) (shiftedSamples k ξ) := by
  constructor
  · apply DifferentiableOn.fun_sum
    intro i _
    exact ((moment_differentiable _).div_const _).const_mul _
  intro n
  have he := Expansion.finite_sum (range k)
    (f := fun i z => ((ξ:ℂ)^i / (i.factorial:ℂ)) •
      ((((k-1-i).factorial:ℂ)⁻¹) • moment (k-1-i) z))
    (a := fun i j => ((ξ:ℂ)^i / (i.factorial:ℂ)) •
      ((((k-1-i).factorial:ℂ)⁻¹) • (j:ℂ)^(k-1-i)))
    (fun i _ => ((expansion_moment (k-1-i) n).scale _).scale _)
  simp only [smul_eq_mul,← div_eq_inv_mul] at he
  refine he.replace (fun j _ => ?_)
  simpa only [Nat.sub_add_cancel hk,shiftedSamples] using divided_binomial ξ j (k-1)

def offset (τ T : ℝ) := T/τ - (⌊T/τ⌋₊:ℝ)

theorem offset_range (hτ : 0 < τ) (hT : 0 < T) : offset τ T ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (div_pos hT hτ).le),
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)⟩

theorem offset_time (hτ : 0 < τ) (T : ℝ) :
    T - τ * offset τ T = (⌊T/τ⌋₊:ℝ) * τ := by
  unfold offset
  field_simp
  ring

def positivePower (k : ℕ) (T : ℝ) : ℂ :=
  if 0 ≤ T then (T:ℂ)^(k-1) / ((k-1).factorial:ℂ) else 0

def lagResponse (B : ℕ → E →L[ℂ] E) (k n : ℕ) (τ T : ℝ) :=
  ∑ i ∈ range (n+1), positivePower k (T-i*τ) • B i

theorem lag_coeff (hτ : 0 < τ) (hT : 0 < T) (hn : T ≤ n*τ)
    (B : ℕ → E →L[ℂ] E) (k : ℕ) :
    lagResponse B k n τ T =
      (τ:ℂ)^(k-1) • conv (shiftedSamples k (offset τ T)) B ⌊T/τ⌋₊ := by
  let m := ⌊T/τ⌋₊
  have hx : m ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hτ).mpr hn)
  have hl : (m:ℝ)*τ ≤ T := (le_div_iff₀ hτ).mp (Nat.floor_le (div_pos hT hτ).le)
  have hu : T < ((m:ℝ)+1)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have hz (i : ℕ) (_ : i ∈ range (n+1)) (hi : i ∉ range (m+1)) :
      positivePower k (T-i*τ) • B i = 0 := by
    have hi' : (m:ℝ) + 1 ≤ i := by exact_mod_cast not_lt.mp (mt mem_range.mpr hi)
    have h : T < i * τ := hu.trans_le (mul_le_mul_of_nonneg_right hi' hτ.le)
    rw [positivePower,ite_eq_right (not_le.mpr (sub_neg.mpr h)),zero_smul]
  rw [lagResponse,← sum_subset (range_mono (Nat.succ_le_succ hx)) hz,conv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => shiftedSamples k (offset τ T) i • B j),
    ← sum_range_reflect (fun i => positivePower k (T-i*τ) • B i),Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjm : ((m-j:ℕ):ℝ)*τ ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m j)) hτ.le).trans hl
  rw [show m.succ-1=m by omega,positivePower,ite_eq_left (sub_nonneg.mpr hjm),
    smul_smul,shiftedSamples,← mul_div_assoc,← mul_pow]
  have h : T-((m-j:ℕ):ℝ)*τ = τ*(offset τ T+j) := by
    rw [Nat.cast_sub hj']
    dsimp [offset,m]
    field_simp
    ring
  rw [h,ofReal_mul,ofReal_add,ofReal_natCast]

#print axioms shifted_samples
#print axioms lag_coeff

end NonLocalLib.Application.H9Continue

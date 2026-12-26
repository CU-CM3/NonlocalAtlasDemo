module

public import NonLocalLib.Application.H9ContinueExpansion
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# H9 · Convolution through a finite time index

Factoring out degree n+1 in the finite polynomial product makes
the coefficient argument independent of any assumption on the
unknown continuation of the solution sequence past time n.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open NonLocalLib.Application.H9Generating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {F : ℂ → ℂ} {G : ℂ → E} {w : ℕ → ℂ} {u : ℕ → E}

omit [NormedSpace ℂ E] in
theorem triangular_sum (f : ℕ → ℕ → E) (n : ℕ) :
    (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => ∑ j ∈ range (n+1-i+1), f i j),
      sum_range_succ (fun i => f i (n+1-i))]
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        (∑ j ∈ range (n+1-i+1), f i j) =
          (∑ j ∈ range (n-i+1), f i j) + f i (n+1-i) := by
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega,sum_range_succ]
    rw [sum_congr rfl he,sum_add_distrib,Nat.sub_self]
    simp only [Nat.zero_add,sum_range_one,add_assoc]

theorem convolution_prefix (w : ℕ → ℂ) (u : ℕ → E) (n : ℕ) (z : ℂ) :
    prefixSum (conv w u) n z = ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
      z^(i+j) • (w i • u j) := by
  rw [← triangular_sum (fun i j => z^(i+j) • (w i • u j))]
  unfold prefixSum conv
  apply sum_congr rfl
  intro k _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w i • u j),Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

def highTerms (w : ℕ → ℂ) (u : ℕ → E) (n : ℕ) (z : ℂ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range i, z^j • (w i • u (n-i+1+j))

theorem highTerms_diff (w : ℕ → ℂ) (u : ℕ → E) (n : ℕ) :
    DifferentiableOn ℂ (highTerms w u n) disc := by
  apply DifferentiableOn.fun_sum
  intro i _
  apply DifferentiableOn.fun_sum
  intro j _
  exact (differentiableOn_id.pow j).smul_const _

theorem finite_product (w : ℕ → ℂ) (u : ℕ → E) (n : ℕ) (z : ℂ) :
    prefixSum w n z • prefixSum u n z =
      prefixSum (conv w u) n z + z^(n+1) • highTerms w u n z := by
  rw [convolution_prefix,highTerms,prefixSum,prefixSum,Finset.sum_smul,
    Finset.smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he := sum_range_add (fun j => z^(i+j) • (w i • u j)) (n-i+1) i
  rw [show n-i+1+i=n+1 by omega] at he
  rw [Finset.smul_sum]
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro j _
    rw [pow_add,smul_eq_mul,smul_smul,smul_smul]
    simp only [mul_assoc,mul_comm (w i)]
  · congr 1
    rw [Finset.smul_sum]
    exact sum_congr rfl fun j _ => by
      rw [show i+(n-i+1+j)=n+1+j by omega,pow_add,mul_smul]

theorem Expansion.product (h : Expansion n F w) (k : Expansion n G u) :
    Expansion n (fun z => F z • G z) (conv w u) := by
  have hd := h.differentiable
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨fun z => highTerms w u n z + A z • prefixSum u n z + F z • B z,
    ((highTerms_diff w u n).fun_add (hA.smul (diff_prefix u n))).fun_add (hd.smul hB),
    fun z hz => ?_⟩
  dsimp only
  have hh : F z • prefixSum u n z =
      prefixSum (conv w u) n z + z^(n+1) • highTerms w u n z +
        z^(n+1) • (A z • prefixSum u n z) := by
    rw [ha z hz,add_smul,finite_product,smul_assoc]
  rw [hb z hz,smul_add,hh,smul_comm (F z),smul_add,smul_add]
  abel

#print axioms Expansion.product

end NonLocalLib.Application.H9Continue

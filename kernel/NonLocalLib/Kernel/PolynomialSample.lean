module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative sampling on a fixed-degree polynomial space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PolynomialSample
open Polynomial Set
variable {k l : ℕ} {f g : ℝ → ℝ}

def Degree (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ t, eval t P = f t

def node (k : ℕ) (i : Fin (k+1)) : ℝ := (i.val:ℝ) / ((k:ℝ)+1)

theorem injective (k : ℕ) : Function.Injective (node k) := by
  intro i j he
  have hp : (k:ℝ)+1 ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective (R := ℝ) ((div_left_inj₀ hp).mp he))

theorem segment (k : ℕ) (i : Fin (k+1)) : node k i ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
    (div_le_one hp).mpr (by exact_mod_cast i.isLt.le)⟩

def weight (k : ℕ) (i : Fin (k+1)) : ℝ :=
  eval 0 (derivative (Lagrange.basis Finset.univ (node k) i))

def cost (k : ℕ) : ℝ := ∑ i, weight k i ^ 2

theorem cost_nonneg (k : ℕ) : 0 ≤ cost k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- No mesh size occurs in the weights. Only the degree is relevant. -/
theorem samples (hf : Degree k f) {v : ℝ} (hd : HasDerivAt f v 0) :
    v = ∑ i, weight k i * f (node k i) := by
  obtain ⟨p,hp,he⟩ := hf
  have hdeg : p.degree < ↑(Finset.univ : Finset (Fin (k+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Finset.card_univ,Fintype.card_fin,Nat.cast_withBot,Nat.cast_withBot,
      WithBot.coe_lt_coe]
    exact Nat.lt_succ_of_le hp
  have h := Lagrange.eq_interpolate_of_eval_eq (fun i => f (node k i))
    (injective k).injOn hdeg (fun i _ => he _)
  have hv : v = eval 0 (derivative p) := hd.unique (by
    simpa only [he] using p.hasDerivAt 0)
  rw [hv,h,Lagrange.interpolate_apply,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul,eval_mul,eval_C,weight,mul_comm]

theorem square (hf : Degree k f) {v : ℝ} (hd : HasDerivAt f v 0) :
    v^2 ≤ cost k * ∑ i, f (node k i) ^ 2 := by
  rw [samples hf hd]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (weight k) _

#print axioms injective
#print axioms segment
#print axioms cost_nonneg
#print axioms samples
#print axioms square

end NonLocalLib.Kernel.PolynomialSample

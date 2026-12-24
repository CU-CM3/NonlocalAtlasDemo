module

public import NonLocalLib.Application.S02AllenEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Quartic dissipation without aliasing

A retained cubic coefficient is a finite convolution at i−j+k=n.
The sum against the solution is the sum of squares of all the
autocorrelations. Its zero-frequency summand gives the logistic term.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

variable (s : Finset ℤ) (a : Coeff)

def mass := ∑ i ∈ s, ‖a i‖^2

def shifts := insert (0:ℤ) (Finset.image₂ (· - ·) s s)

def corr (p : ℤ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, if i-j=p then a i * conj (a j) else 0

def reaction (n : ℤ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if n-k=i-j then a i * conj (a j) * a k else 0

theorem correlation (n : ℤ) :
    reaction s a n = ∑ p ∈ shifts s, corr s a p * ∑ k ∈ s, if n-k=p then a k else 0 := by
  unfold corr
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := shifts s)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s := shifts s)]
  apply Finset.sum_congr rfl
  intro j hj
  have h : i-j ∈ shifts s :=
    Finset.mem_insert_of_mem (Finset.mem_image₂.mpr ⟨i,hi,j,hj,rfl⟩)
  rw [Finset.sum_eq_single_of_mem (i-j) h]
  · simp [Finset.mul_sum, mul_ite]
  · intro p _ hp
    simp [Ne.symm hp]

theorem pairing :
    ∑ n ∈ s, reaction s a n * conj (a n) =
    ∑ p ∈ shifts s, corr s a p * conj (corr s a p) := by
  simp_rw [correlation, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [mul_assoc (corr s a p)]
  rw [← Finset.mul_sum]
  congr 1
  unfold corr
  simp only [map_sum,Finset.sum_mul,ite_mul,apply_ite (conj : ℂ →+* ℂ),map_mul,
    map_zero,starRingEnd_self_apply,zero_mul]
  simp [mul_comm]

theorem corr_zero : corr s a 0 = (mass s a : ℂ) := by
  unfold mass corr
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · intro j _ h
    simp [sub_eq_zero,h.symm]

theorem dissipation :
    mass s a ^ 2 ≤ ∑ n ∈ s, (reaction s a n * conj (a n)).re := by
  rw [← Complex.re_sum, pairing, Complex.re_sum]
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h := Finset.single_le_sum (f := fun p => ‖corr s a p‖^2)
    (fun p _ => sq_nonneg _) (show 0 ∈ shifts s by simp [shifts])
  simpa [corr_zero,Real.norm_eq_abs] using h

#print axioms dissipation

end NonLocalLib.Application.S02.Allen

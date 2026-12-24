module

public import NonLocalLib.Application.S12InterpolationIntegerGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform lower bound on lattice Gram matrices

Each coordinate contributes a factor 1/3 in the lower
bound. The result holds for arbitrary finite subsets,
without any rectangular structure of the observed sites.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {κ : Type*} [Fintype κ]

variable {P : κ → κ → ℝ}

theorem GramNonneg.scalar_lower (p : GramNonneg P) (x : κ → ℤ) (a : κ → ℝ) :
    1/3 * quad (fun i j => P i j * kr (x i) (x j)) a ≤
    quad (fun i j => P i j * phi (|(x i:ℝ)-x j|/2)) a := by
  have t := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/6) (p.neighbor x a)
  apply (le_add_of_nonneg_right t).trans_eq
  simp only [quad,Finset.mul_sum,← Finset.sum_add_distrib,integer_phi]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def gridProduct (I : Finset ι) (X : κ → ι → ℤ) (p q : κ) :=
  ∏ i ∈ I, phi (|(X p i:ℝ)-X q i|/2)

def sameProduct (I : Finset ι) (X : κ → ι → ℤ) (p q : κ) :=
  ∏ i ∈ I, kr (X p i) (X q i)

omit [DecidableEq ι] [Fintype ι] in
theorem gram_coordinates (I : Finset ι) (X : κ → ι → ℤ) (p : GramNonneg P) :
    GramNonneg (fun j k => P j k * gridProduct I X j k) := by
  induction I using Finset.induction_on with
  | empty => simpa [gridProduct] using p
  | @insert i I hi ih =>
    simpa only [gridProduct,Finset.prod_insert hi,mul_assoc,mul_left_comm,mul_comm]
      using ih.hats (fun j => X j i)

omit [DecidableEq ι] [Fintype ι] in
theorem lattice_compare (I : Finset ι) (X : κ → ι → ℤ)
    (p : GramNonneg P) (a : κ → ℝ) :
    (1/3:ℝ)^I.card * quad (fun j k => P j k * sameProduct I X j k) a ≤
      quad (fun j k => P j k * gridProduct I X j k) a := by
  induction I using Finset.induction_on generalizing P with
  | empty => simp [sameProduct,gridProduct]
  | @insert i I hi ih =>
    have e := ih (p.coordinate (fun j => X j i))
    have r := (gram_coordinates I X p).scalar_lower (fun j => X j i) a
    have h := (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 1/3))
    have g : (fun j k => P j k * kr (X j i) (X k i) * gridProduct I X j k) =
        (fun j k => P j k * gridProduct I X j k * kr (X j i) (X k i)) := by
      funext j k
      ring
    rw [g] at h
    simpa only [sameProduct,gridProduct,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      pow_succ,mul_assoc,mul_left_comm,mul_comm] using h.trans r

omit [DecidableEq ι] in
theorem lattice_gram (X : κ → ι → ℤ) (e : Injective X) (a : κ → ℝ) :
    (1/3:ℝ)^Fintype.card ι * (∑ j, (a j)^2) ≤ quad (gridProduct Finset.univ X) a := by
  have r := lattice_compare Finset.univ X (gram_one κ) a
  simp only [one_mul,Finset.card_univ] at r
  have h : quad (sameProduct Finset.univ X) a = ∑ j, (a j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp [sameProduct,kr,sq]
    · intro k _ ne
      obtain ⟨i,hi⟩ : ∃ i, X j i ≠ X k i := by
        by_contra! hh
        exact ne (e (funext hh)).symm
      have z : sameProduct Finset.univ X j k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kr,hi])
      rw [z,mul_zero]
    simp
  rw [h] at r
  exact r

#print axioms lattice_gram

end NonLocalLib.Application.S12.Interpolation

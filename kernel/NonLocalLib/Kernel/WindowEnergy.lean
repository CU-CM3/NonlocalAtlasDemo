module

public import NonLocalLib.Kernel.WindowAverages
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy and current identities for symmetric weights
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Window

open scoped Classical

variable {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (u : ι → ℝ)

def out (i : ι) := ∑ j, w i j * (u i - u j)

theorem green (hs : ∀ i j, w i j = w j i) (v : ι → ℝ) :
    ∑ i, ∑ j, w i j*(u i-u j)*(v i-v j) = 2*∑ i, v i * out w u i := by
  have he : ∑ i, ∑ j, v j * (w i j * (u i-u j)) = -∑ i, v i * out w u i := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [out,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  calc
    _ = ∑ i, (v i * out w u i - ∑ j, v j * (w i j * (u i-u j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [out,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,he]; ring

theorem total (hs : ∀ i j, w i j = w j i) : ∑ i, out w u i = 0 := by
  have he := green w u hs (fun _ => 1)
  simp only [sub_self,mul_zero,Finset.sum_const_zero,one_mul] at he
  linarith

theorem budget (hs : ∀ i j, w i j = w j i) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, out w u i ≤ B) :
    ∑ i, ∑ j, w i j*(u i-u j)^2 ≤ 2*Fintype.card ι*B := by
  have he := green w u hs u
  simp_rw [mul_assoc,← sq] at he
  rw [he,mul_assoc]
  have h (i : ι) : u i * out w u i ≤ B := by
    exact (mul_le_mul_of_nonneg_left (hc i) (hu i).1).trans (mul_le_of_le_one_left hB (hu i).2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

end NonLocalLib.Kernel.Window

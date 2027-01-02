module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Control of oscillation between finite subsets by the graph energy
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Window

open scoped Classical

variable {ι : Type*}

def avg (s : Finset ι) (u : ι → ℝ) : ℝ := (∑ i ∈ s, u i) / s.card

theorem scale {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) :
    (s.card:ℝ)*avg s u = ∑ i ∈ s, u i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hs).ne')

theorem rectangle {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty) (u : ι → ℝ) :
    ((s.card:ℝ)*t.card) * (avg s u - avg t u)^2 ≤
      ∑ i ∈ s, ∑ j ∈ t, (u i-u j)^2 := by
  have hp : 0 < (s.card:ℝ)*t.card := by
    have := Finset.card_pos.mpr hs
    have := Finset.card_pos.mpr ht
    positivity
  have hb := sq_sum_le_card_mul_sum_sq (s:=s ×ˢ t) (f:=fun p => u p.1-u p.2)
  rw [Finset.card_product,Nat.cast_mul,Finset.sum_product,Finset.sum_product] at hb
  have he : (∑ i ∈ s, ∑ j ∈ t, (u i-u j)) =
      (s.card:ℝ)*t.card*(avg s u - avg t u) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    rw [← scale ht u,← scale hs u]
    ring
  rw [he,mul_pow, pow_two ((s.card:ℝ)*t.card),mul_assoc] at hb
  exact (mul_le_mul_iff_right₀ hp).mp hb

theorem sub_energy [Fintype ι] (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (hnear : ∀ i ∈ s, ∀ j ∈ t, 1 ≤ w i j) (u : ι → ℝ) :
    (s.card:ℝ)*t.card*(avg s u - avg t u)^2 ≤ ∑ i, ∑ j, w i j*(u i-u j)^2 := by
  refine (rectangle hs ht u).trans ?_
  have hn (i j : ι) : 0 ≤ w i j*(u i-u j)^2 := mul_nonneg (hw i j) (sq_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => Finset.sum_nonneg fun j _ => hn i j))
  refine Finset.sum_le_sum fun i hi => le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ t) fun j _ _ => hn i j)
  exact Finset.sum_le_sum fun j hj => le_mul_of_one_le_left (sq_nonneg _) (hnear i hi j hj)

end NonLocalLib.Kernel.Window

module

public import NonLocalLib.Kernel.WindowEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extremal vertices stay near the local means
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Window

open scoped Classical

variable {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {u : ι → ℝ}

theorem top (hw : ∀ i j, 0 ≤ w i j) {i : ι} (hm : ∀ j, u j ≤ u i)
    {s : Finset ι} (hs : s.Nonempty) (hc : ∀ j ∈ s, 1 ≤ w i j) :
    (s.card:ℝ)*(u i-avg s u) ≤ out w u i := by
  rw [mul_sub,scale hs,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun j _ _ => mul_nonneg (hw i j) (sub_nonneg.mpr (hm j))))
  exact Finset.sum_le_sum fun j hj =>
    le_mul_of_one_le_left (sub_nonneg.mpr (hm j)) (hc j hj)

theorem bottom (hw : ∀ i j, 0 ≤ w i j) {i : ι} (hm : ∀ j, u i ≤ u j)
    {s : Finset ι} (hs : s.Nonempty) (hc : ∀ j ∈ s, 1 ≤ w i j) :
    (s.card:ℝ)*(avg s u-u i) ≤ -out w u i := by
  have hm' (j : ι) : -u j ≤ -u i := neg_le_neg (hm j)
  have he := top (u:=fun j => -u j) hw hm' hs hc
  have h1 : avg s (fun j => -u j) = -avg s u := by
    simp only [avg,Finset.sum_neg_distrib,neg_div]
  have h2 : out w (fun j => -u j) i = -out w u i := by
    rw [out,out,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1,h2,neg_sub_neg] at he
  exact he

end NonLocalLib.Kernel.Window

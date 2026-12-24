module

public import NonLocalLib.Kernel.Quadrature
import Mathlib.Tactic.Ring

/-!
# Quadratic reproduction by coordinate symmetries

Reflection and exchange of coordinate axes determine the whole second
moment from a scalar trace. These statements use arbitrary finite weighted
stencils. They do not require nonnegative weights or a Cartesian mesh.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.SymmetricMoments

open Quadrature

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted nodes can be reindexed by a reflection in each coordinate.
For exchanges it suffices to match one coordinate at a time. -/
structure AxisSymmetric [DecidableEq κ] (w : ι → ℝ) (z : ι → κ → ℝ) : Prop where
  reflect : ∀ k : κ, ∃ e : Equiv.Perm ι, ∀ i,
    w (e i) = w i ∧ ∀ l, z (e i) l = if l = k then -z i l else z i l
  exchange : ∀ k l : κ, ∃ e : Equiv.Perm ι, ∀ i,
    w (e i) = w i ∧ z (e i) k = z i l

def lengthSq (x : κ → ℝ) : ℝ := ∑ k, x k ^ 2

def quadratic (M : κ → κ → ℝ) (x : κ → ℝ) : ℝ :=
  ∑ k, ∑ l, M k l * (x k * x l)

/-- With the convention `quadratic M x = xᵀMx`, the symmetric second
difference has a factor two. No symmetry of M is required. -/
theorem quadratic_pair (M : κ → κ → ℝ) (x y : κ → ℝ) :
    quadratic M (x + y) + quadratic M (x - y) - 2 * quadratic M x =
      ∑ k, ∑ l, (2 * M k l) * (y k * y l) := by
  simp only [quadratic, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq κ] {w : ι → ℝ} {z : ι → κ → ℝ} {r : ℝ}

/-- Reindex the sums to cancel all mixed moments and equalize the diagonal
ones. The trace then fixes their common value r. -/
theorem AxisSymmetric.second (hs : AxisSymmetric w z)
    (htrace : eval Finset.univ w (fun i => lengthSq (z i)) = Fintype.card κ * r)
    (k l : κ) :
    eval Finset.univ w (fun i => z i k * z i l) = if k = l then r else 0 := by
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    have hd (j : κ) : ∑ i, w i * z i j ^ 2 = eval Finset.univ w (fun i => z i k * z i k) := by
      obtain ⟨e, he⟩ := hs.exchange j k
      rw [← Equiv.sum_comp e (fun i => w i * z i j ^ 2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [(he i).1, (he i).2, sq]
    let : Nonempty κ := ⟨k⟩
    apply mul_left_cancel₀ (show (Fintype.card κ : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    simp only [eval, lengthSq, Finset.mul_sum] at htrace
    rw [Finset.sum_comm] at htrace
    simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htrace
    exact htrace
  · rw [ite_eq_right hkl, ← self_eq_neg]
    obtain ⟨e, he⟩ := hs.reflect k
    unfold eval
    conv_lhs => rw [← Equiv.sum_comp e (fun i => w i * (z i k * z i l))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(he i).1, (he i).2 k, (he i).2 l, ite_eq_left rfl, ite_eq_right (Ne.symm hkl)]
    ring

/-- Under the scalar trace condition the weighted symmetric second
difference of every quadratic is twice r times the matrix trace. -/
theorem AxisSymmetric.quadratic_eval (hs : AxisSymmetric w z)
    (htrace : eval Finset.univ w (fun i => lengthSq (z i)) = Fintype.card κ * r)
    (M : κ → κ → ℝ) (x : κ → ℝ) :
    eval Finset.univ w (fun i =>
      quadratic M (x + z i) + quadratic M (x - z i) - 2 * quadratic M x) =
      ∑ k, (2 * M k k) * r := by
  simp only [eval, quadratic_pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (2 * M k l) * (if k = l then r else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← hs.second htrace k l, eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [mul_ite]

end NonLocalLib.Kernel.SymmetricMoments

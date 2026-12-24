module

public import NonLocalLib.Application.S12DualTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · Finite synthesis and exact coefficient recovery
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {h : ι → ℝ} {k l : ι → ℤ}

def expansion (f : Atom) (h : ι → ℝ) (S : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :=
  ∑ k ∈ S, tensorAtom f h k x * c k

theorem expand_product {f g : Atom} (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    expansion f h S c x * expansion g h S c x =
      ∑ k ∈ S, ∑ l ∈ S, (tensorAtom f h k x * tensorAtom g h l x) * (c k * c l) := by
  unfold expansion
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem expansion_integrable (hh : ∀ i, 0 < h i) {f g : Atom} (a : Coupled f g)
    (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℝ) :
    Integrable (fun x => expansion f h S c x * expansion g h S c x) := by
  simp only [expand_product]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (tensorAtom_integrable hh a k l).mul_const _

theorem expansion_diagonal (hh : ∀ i, 0 < h i) {g : Atom} (a : Coupled dualFactor g)
    {A : ℝ} (p : ∀ {d : ℝ}, 0 < d → ∀ m n : ℤ,
      (∫ t, dualFactor d t m * g d t n) = if m=n then A*d else 0)
    (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℝ) :
    (∫ x, expansion dualFactor h S c x * expansion g h S c x) =
      A^Fintype.card ι * (∏ i, h i) * (∑ k ∈ S, (c k)^2) := by
  have i (k l : ι → ℤ) := (tensorAtom_integrable hh a k l).mul_const (c k * c l)
  simp only [expand_product]
  rw [integral_finsetSum S (fun k _ => integrable_finsetSum _ (fun l _ => i k l)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finsetSum S (fun l _ => i k l)]
  simp only [integral_mul_const,dual_pairing hh p,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq,ite_eq_left hk, sq]

end NonLocalLib.Application.S12.Interpolation

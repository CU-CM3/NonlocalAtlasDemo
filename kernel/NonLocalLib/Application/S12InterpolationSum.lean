module

public import NonLocalLib.Application.S12InterpolationProducts
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Recovery of the all-lattice interpolation formula

The product rule is identified with the full sum on ℤᵈ
of the cubic shape function times the nodal data. All
terms outside a finite rectangle vanish. No growth
condition on the lattice data is used.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable [Fintype ι]

def rectangle (h x : ι → ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (knot (h i) (x i)-1) (knot (h i) (x i)+2))

def RK (h : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑' k : ι → ℤ, shape h k x * u (lattice h k)

theorem zero_outside (hh : ∀ i, 0 < h i) {k : ι → ℤ} (out : k ∉ rectangle h x) :
    shape h k x = 0 := by
  simp only [rectangle,Fintype.mem_piFinset,Finset.mem_Icc,not_forall] at out
  obtain ⟨i,hi⟩ := out
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact factor_far (hh i) (not_and_or.mp hi |>.imp not_le.mp not_le.mp)

theorem sampled_expansion (hh : ∀ i, 0 < h i) (u : ScalarMap ι) (x : ι → ℝ) :
    tensor h (axes ι) u x =
      tensor h (axes ι)
        (fun y => ∑ k ∈ rectangle h x, spike h k y * u (lattice h k)) x := by
  apply local_tensor (Finset.nodup_toList _)
  intro y chosen _
  choose k l r e using (fun i => chosen i (by simp))
  have mk : k ∈ rectangle h x :=
    Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨l i,r i⟩
  have eq : y = lattice h k := funext e
  rw [eq]
  simp only [spike_at hh,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mk,ite_true]

theorem tensor_RK (hh : ∀ i, 0 < h i) (u : ScalarMap ι) :
    tensor h (axes ι) u = RK h u := by
  funext x
  rw [sampled_expansion hh u x]
  let f (k : ι → ℤ) (y : ι → ℝ) := spike h k y * u (lattice h k)
  rw [tensor_sum h (axes ι) (rectangle h x) f]
  unfold RK
  rw [tsum_eq_sum (s := rectangle h x) (fun k hk => by rw [zero_outside hh hk,zero_mul])]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [tensor_scale,spike_rule hh]

#print axioms tensor_RK

end NonLocalLib.Application.S12.Interpolation

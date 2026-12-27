module

public import NonLocalLib.Application.N4MeshApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine interpolation by compatible nodal coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

namespace Grid

variable (M : Grid Ω R h)


def val (f : E → ℝ) (x : E) := ∑ a ∈ M.nodes, M.coord a x * f a

def lin (f : E → ℝ) := Ω.indicator (M.val f)

theorem lin_zero (f : E → ℝ) (hx : x ∉ Ω) : M.lin f x = 0 := indicator_of_notMem hx _

theorem nearby (hK : K ∈ M.cells) (hx : x ∈ K) (hv : M.val f x ≠ 0) :
    ∃ y ∈ tsupport f, dist x y ≤ h := by
  by_contra! he
  apply hv
  refine Finset.sum_eq_zero fun a ha => ?_
  by_cases hw : M.coord a x = 0
  · rw [hw,zero_mul]
  have ht := M.local_nodes K hK x hx a ha hw
  have h0 : f a = 0 := of_not_not fun hn => (he a (subset_closure hn)).not_ge
    ((M.diam K hK x hx a ht).trans (M.fine K hK))
  rw [h0,mul_zero]

theorem lin_value (hi : cthickening h (tsupport f) ⊆ Ω)
    (hK : K ∈ M.cells) (hx : x ∈ K) : M.lin f x = M.val f x := by
  by_cases h : x ∈ Ω
  · exact indicator_of_mem h _
  rw [M.lin_zero f h]
  symm
  by_contra he
  obtain ⟨y,hy,hxy⟩ := M.nearby hK hx he
  exact h (hi (mem_cthickening_of_dist_le _ y _ _ hy hxy))

theorem lin_cell (hi : cthickening h (tsupport f) ⊆ Ω)
    (hK : K ∈ M.cells) : OnCell K (M.lin f) := by
  classical
  have h (a : E) : OnCell K (fun x => if a ∈ M.nodes then M.coord a x else 0) := by
    by_cases ha : a ∈ M.nodes
    · simpa [ha] using M.affine K hK a ha
    exact ⟨0,fun _ _ _ _ => by simp [ha]⟩
  choose T hT using h
  refine ⟨∑ a ∈ M.nodes, f a • T a,?_⟩
  intro x hx y hy
  rw [M.lin_value hi hK hx,M.lin_value hi hK hy]
  unfold val
  rw [← Finset.sum_sub_distrib,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht := hT a x hx y hy
  simp [ha] at ht
  rw [LinearMap.smul_apply,smul_eq_mul,map_sub,← ht]
  ring

end Grid

end NonLocalLib.Application.N4.Conforming

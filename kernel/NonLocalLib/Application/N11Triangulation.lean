module

public import NonLocalLib.Application.N11HatSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · From locally comparable simplices to incident cells

Use only the elementary geometric facts about a simplicial mesh needed
by the P1 argument. Boundary degrees may be removed. The same C bounds
the diameter to inradius ratio and the size ratio at a common free node.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set
open scoped Classical

variable {d : ℕ} {ι : Type*}
  {t C hmin h : ℝ} {φ : ι → Space d → ℝ}

/-- Free vertices and the zero-extended affine nodal basis on a finite
mesh. The trace condition refers to the boundary of the full union. -/
structure Triangulation (φ : ι → Space d → ℝ) (t C hmin h : ℝ) where
  count : ℕ
  T : Fin count → Set (Space d)
  c : Fin count → Space d
  size : Fin count → ℝ
  nodes : Fin count → Finset ι
  pos : ι → Space d
  select : ι → Fin count
  compact : ∀ k, IsCompact (T k)
  convex : ∀ k, Convex ℝ (T k)
  separate : ∀ k l, k ≠ l → Disjoint (interior (T k)) (interior (T l))
  first : 0 < hmin
  shape : 1 ≤ C
  bounds : ∀ k, size k ∈ Icc hmin h
  inball : ∀ k, closedBall (c k) (size k / C) ⊆ T k
  diameter : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, dist x y ≤ size k
  localSize : ∀ k l i, i ∈ nodes k → i ∈ nodes l → size k ≤ C * size l
  number : ∀ k, (nodes k).card ≤ d+1
  chosen : ∀ i, i ∈ nodes (select i)
  vertex : ∀ k i, i ∈ nodes k → pos i ∈ T k
  measurable : ∀ i, Measurable (φ i)
  piecewise : ∀ i k, ContinuousOn (φ i) (T k) ∧ AffineOnCell (φ i) (T k)
  range : ∀ i x, φ i x ∈ Icc (0:ℝ) 1
  outside : ∀ i x, x ∉ ⋃ k, T k → φ i x = 0
  off : ∀ i k, i ∉ nodes k → ∀ x ∈ T k, φ i x = 0
  values : ∀ i j, φ i (pos j) = if i = j then 1 else 0
  trace : 1 ≤ t → ∀ i, ∀ x ∈ frontier (⋃ k, T k), φ i x = 0

def volumeFactor (d : ℕ) (C : ℝ) := (1/C)^d * ballSize d
def supportFactor (d : ℕ) (C : ℝ) := (2*C^3)^d * ballSize d

namespace Triangulation

variable (m : Triangulation φ t C hmin h)

include m in
theorem C_pos : 0 < C := lt_of_lt_of_le zero_lt_one m.shape

theorem cell_pos (k) : 0 < m.size k := m.first.trans_le (m.bounds k).1

def rad (i) := m.size (m.select i) / C^2

theorem rad_pos (i) : 0 < m.rad i := div_pos (m.cell_pos _) (pow_pos m.C_pos 2)

theorem rad_le (i) : m.rad i ≤ m.size (m.select i) :=
  div_le_self (m.cell_pos _).le (one_le_pow₀ m.shape)

theorem inscribed {i k} (hi : i ∈ m.nodes k) : closedBall (m.c k) (m.rad i) ⊆ m.T k := by
  have hs := m.localSize _ _ i (m.chosen _) hi
  apply Set.Subset.trans _ (m.inball k)
  apply closedBall_subset_closedBall
  unfold rad
  have := m.C_pos
  field_simp
  linarith

theorem cell_volume (k) :
    volumeFactor d C * (m.size k)^d ≤ volume.real (m.T k) := by
  have hr := div_pos (m.cell_pos k) m.C_pos
  have h₁ := measureReal_mono (ball_subset_closedBall.trans (m.inball k))
    ((m.compact k).measure_lt_top (μ:=volume)).ne
  rw [ball_scale _ hr,rpow_natCast] at h₁
  refine le_trans (le_of_eq ?_) h₁
  unfold volumeFactor
  rw [show m.size k/C=(1/C)*m.size k by ring,mul_pow]
  ring

theorem separated : ∀ᵐ x ∂volume, ∀ k l, x ∈ m.T k → x ∈ m.T l → k = l := by
  have hint : ∀ᵐ x ∂volume, ∀ k, x ∈ m.T k → x ∈ interior (m.T k) := by
    refine ae_all_iff.mpr fun k => ae_iff.mpr ?_
    apply measure_mono_null _ ((m.convex k).addHaar_frontier volume)
    intro x hx
    have hx' := not_imp.mp (show ¬(x ∈ m.T k → x ∈ interior (m.T k)) from hx)
    exact ⟨subset_closure hx'.1,hx'.2⟩
  filter_upwards [hint] with x hx
  exact fun k l hk hl => by
    by_contra hkl
    exact Set.disjoint_left.mp (m.separate k l hkl) (hx k hk) (hx l hl)

variable [Fintype ι]

theorem overlap : ∀ᵐ x ∂volume, (active φ x).card ≤ d+1 ∧
    ({i | x ∈ m.T (m.select i)} : Finset ι).card ≤ d+1 := by
  filter_upwards [m.separated] with x hx
  by_cases hmem : x ∈ ⋃ k, m.T k
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hmem
    constructor
    · refine (Finset.card_le_card ?_).trans (m.number k)
      intro i hi
      by_contra h
      exact (Finset.mem_filter.mp hi).2 (m.off i k h _ hk)
    · refine (Finset.card_le_card ?_).trans (m.number k)
      intro i hi
      have he := hx k (m.select i) hk (Finset.mem_filter.mp hi).2
      rw [he]
      exact m.chosen i
  · have he (i) := m.outside i x hmem
    have hn (i) : x ∉ m.T (m.select i) := fun h => hmem (mem_iUnion.mpr ⟨_,h⟩)
    simp [active,he,hn]

def patchData : Patch ι d where
  node := m.pos
  cells i := m.T (m.select i)
  meas _ := (m.compact _).measurableSet
  finite _ := (m.compact _).measure_lt_top.ne
  overlap := m.overlap.mono fun _ h => h.2
  midpoint i x hx := by
    rw [half,smul_add]
    exact m.convex _ hx (m.vertex _ _ (m.chosen _)) (by norm_num) (by norm_num) (by norm_num)

theorem interpolates (a : ι → ℝ) : m.patchData.values (field φ a) a := by
  intro i x hx
  have h₀ : field φ a (m.pos i) = a i := by simp [field,m.values]
  change 2*field φ a (half (m.pos i) x) = _
  have he j : φ j (half (m.pos i) x) = (1/2)*(φ j x + φ j (m.pos i)) := by
    have h := (m.piecewise j (m.select i)).2 x hx (m.pos i)
      (m.vertex _ _ (m.chosen i)) (1/2) (by norm_num) (by norm_num)
    rw [show 1-(1/2:ℝ) = 1/2 by norm_num,one_div] at h
    rw [half,smul_add,h]
    ring
  conv_rhs => arg 2; rw [← h₀]
  simp only [field,he,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms separated
#print axioms interpolates

end Triangulation
end NonLocalLib.Application.N11.Critical

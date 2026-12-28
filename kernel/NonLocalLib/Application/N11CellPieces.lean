module

public import NonLocalLib.Application.N11HatGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# N11 · Cell decomposition of a zero-extended P1 basis function

For small orders one may retain boundary nodes. The resulting function
can jump across the boundary. Split it into simple cell pieces, with
no smoothness assumption on the extension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set
open NonLocalLib.Kernel.BondScale hiding energy
open scoped Classical

variable {d : ℕ} {ι : Type*}
  {t C hmin h : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h)

def part (i) (k : Fin m.count) := (m.T k).indicator (φ i)

theorem piece (i k) : Piece (m.part i k) (m.c k) (m.rad i) := by
  have hm := (m.compact k).measurableSet
  have hsq : Square (m.part i k) := by
    refine ⟨(m.measurable i).indicator hm,?_⟩
    apply (((m.hat i).square.finite).indicator hm).congr
    filter_upwards with x
    by_cases hx : x ∈ m.T k <;> simp [part,hx]
  have hn (x) : 0 ≤ m.part i k x := by
    by_cases hx : x ∈ m.T k
    · simpa only [part,indicator_of_mem hx] using (m.range i x).1
    simp [part,hx]
  by_cases hi : i ∈ m.nodes k
  · apply piece_of_affine hsq hn (m.T k) (m.inscribed hi)
    · intro x hx
      exact indicator_of_notMem hx _
    intro x hx y hy r hr h1
    have hz := m.convex k hx hy (sub_nonneg.mpr h1) hr (sub_add_cancel 1 r)
    simp only [part,indicator_of_mem hz,indicator_of_mem hx,indicator_of_mem hy]
    exact (m.piecewise i k).2 x hx y hy r hr h1
  have he (x) : m.part i k x = 0 := by
    by_cases hx : x ∈ m.T k
    · rw [part,indicator_of_mem hx,m.off i k hi x hx]
    exact indicator_of_notMem hx _
  exact ⟨hsq,hn,fun _ _ _ _ _ _ => by simp [he]⟩

theorem total_power (i) (n : ℕ) (hn : n ≠ 0) :
    ∀ᵐ x ∂volume, (φ i x)^n = ∑ k, (m.part i k x)^n := by
  filter_upwards [m.separated] with x hx
  by_cases hm : x ∈ ⋃ k, m.T k
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [part,indicator_of_mem hk]
    intro j _ hj
    have hh : x ∉ m.T j := fun h => hj (hx j k h hk)
    rw [part,indicator_of_notMem hh,zero_pow hn]
  have he (k) : x ∉ m.T k := fun h => hm (mem_iUnion.mpr ⟨k,h⟩)
  simp [part,m.outside i x hm,he,zero_pow hn]

def split (i) : Split (φ i) (m.rad i) where
  cells := m.count
  center := m.c
  part := m.part i
  piece := m.piece i
  total := by simpa only [pow_one] using m.total_power i 1 one_ne_zero
  squares := m.total_power i 2 (by decide)

variable [Fintype ι]

def mesh : Mesh φ t (volumeFactor d C) (supportFactor d C) 1 hmin h where
  patch := m.patchData
  radius := m.rad
  hat := m.hat
  pos := mul_pos (pow_pos (one_div_pos.mpr m.C_pos) _) (ball_pos d)
  first := m.first
  largest i := (m.rad_le i).trans (m.bounds _).2
  localVolume i := by
    have hf : 0 < volumeFactor d C := mul_pos (pow_pos (one_div_pos.mpr m.C_pos) _) (ball_pos d)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m.rad_pos i).le (m.rad_le i) d)
      hf.le).trans (m.cell_volume _)
  minVolume i := by
    have hf : 0 < volumeFactor d C := mul_pos (pow_pos (one_div_pos.mpr m.C_pos) _) (ball_pos d)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.first.le (m.bounds (m.select i)).1 d)
      hf.le).trans (m.cell_volume _)
  overlaps := m.overlap.mono fun _ h => h.1
  affine := m.interpolates
  extension i := by
    rcases lt_or_ge t 1 with ht|ht
    · exact Or.inl ⟨ht,⟨m.split i⟩⟩
    exact Or.inr (m.slope ht i)

#print axioms piece
#print axioms total_power
#print axioms mesh
end NonLocalLib.Application.N11.Critical.Triangulation

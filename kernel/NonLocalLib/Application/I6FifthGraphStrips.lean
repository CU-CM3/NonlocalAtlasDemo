module

public import NonLocalLib.Application.I6FifthOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight boundary strips for arbitrary local Lipschitz graphs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Facets
variable {α : Type*} [Fintype α] (V : Facets T α)

variable {δ K L : ℝ}

def collar (hδ : δ ∈ Ioc (0:ℝ) 1) (b : Trim V K δ)
    (hl : (∑ i, ‖(V.S i).v‖) ≤ L) (h₀ : 1 ≤ L) (h₁ : (Fintype.card α:ℝ) ≤ L)
    (h₂ : K ≤ L) (hk : 0 ≤ K) : Collar T V.surface L δ where
  cut := b.p
  interior_cut := b.inner
  size := b.size
  rays := V.rays δ
  length := V.speeds hδ.1.le hl
  entry g hg hp := by
    obtain ⟨hi,he⟩ := V.entry hg δ
    exact ⟨hi,he.le.trans (le_mul_of_one_le_left (integral_nonneg hp) h₀)⟩
  bulk _ hg hp := V.lower hg hp hδ h₁
  cover _ hg hp := V.cover_cost hg hp hδ b hk h₂

theorem strips [NeZero d] : ∃ L, Strips T V.surface L := by
  obtain ⟨K,hk,hb⟩ := V.trims
  let B := ∑ i, ‖(V.S i).v‖
  let L := max (max 1 B) (max (Fintype.card α:ℝ) K)
  have hl : B ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h₀ : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : (Fintype.card α:ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : K ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,V.boundary,⟨h₀,fun δ hδ => ?_⟩,?_⟩
  · obtain ⟨b⟩ := hb δ hδ
    exact ⟨V.collar hδ b hl h₀ h₁ h₂ hk⟩
  obtain ⟨b⟩ := hb 1 ⟨zero_lt_one,le_rfl⟩
  refine ⟨V.collar ⟨zero_lt_one,le_rfl⟩ b hl h₀ h₁ h₂ hk,fun g hg hp => ?_⟩
  change _ ≤ L * ∫ z, g z.1 ∂V.rays 1
  rw [(V.entry hg 1).2]
  exact le_mul_of_one_le_left (integral_nonneg hp) h₀

end Facets

-- claim: I6-t5-10@1
/-- Construction of all strip and cutoff data from the local graph
definition of Lipschitz boundary. Convexity is unnecessary here. -/
theorem LipschitzBase.strips [NeZero d] (hL : LipschitzBase T) :
    ∃ τ : Measure (Plane d), IsFiniteMeasure τ ∧ ∃ L, Strips T τ L := by
  obtain ⟨α,hα,⟨V⟩⟩ := finite_charts hL
  exact ⟨V.surface,inferInstance,V.strips⟩

namespace LipschitzBase
#print axioms strips
end LipschitzBase

end NonLocalLib.Application.I6.Graded.Fifth

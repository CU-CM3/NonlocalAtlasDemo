module

public import NonLocalLib.Application.I6FifthCellSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint physical interiors from the simplicial face condition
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
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)


def distinct := ∀ i k, i ≠ k → ∃ j, j ∈ (R.S i).nodes ∧ j ∉ (R.S k).nodes

theorem shared_zero {i k : ι} {j : σ} (hj : j ∈ (R.S i).nodes)
    (hn : j ∉ (R.S k).nodes) {x : Plane d} (hi : x ∈ piece R.board i)
    (hk : x ∈ piece R.board k) : (R.S i).val j x = 0 := by
  rw [LinearCell.val,show (0:ℝ) = linearEval 0 (0:Plane d) x by simp [linearEval]]
  refine LinearCell.hull_eq ?_ (R.shared i k ⟨hi,hk⟩)
  rintro _ ⟨l,⟨hl,hk'⟩,rfl⟩
  rw [(R.S i).values j hj l hl,ite_eq_right (by rintro rfl; exact hn hk')]
  simp [linearEval]

theorem disjoint (hd : R.distinct) :
    Pairwise (fun i k => Disjoint (interior (piece R.board i)) (interior (piece R.board k))) := by
  intro i k hik
  obtain ⟨j,hj,hn⟩ := hd i k hik
  apply Set.disjoint_left.mpr
  intro x hi hk
  have he : (R.S i).val j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi,mem_interior_iff_mem_nhds.mp hk] with y hy hz
    exact R.shared_zero hj hn hy hz
  have hf : HasFDerivAt ((R.S i).val j) (innerSL ℝ ((R.S i).g j)) x :=
    ((innerSL ℝ ((R.S i).g j)).hasFDerivAt).const_add ((R.S i).a j)
  have hz := (hf.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0:ℝ) x)
  have hg : (R.S i).g j = 0 := inner_self_eq_zero.mp
    (congrArg (fun l : Plane d →L[ℝ] ℝ => l ((R.S i).g j)) hz)
  have h₁ := (R.S i).nodal hj hj
  have h₀ := he.eq_of_nhds
  simp only [LinearCell.val,linearEval,hg,inner_zero_left,add_zero,ite_true] at h₁ h₀
  exact zero_ne_one (h₀.symm.trans h₁)

#print axioms disjoint

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth

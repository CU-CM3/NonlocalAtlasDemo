module

public import NonLocalLib.Application.I6FifthShapes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global zero extension with the cellwise Lipschitz constant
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

namespace Shapes
variable (P : Shapes T)

def modulus (T : Board d h C N ι σ) : ℝ≥0 := ⟨C/h,div_nonneg T.bound T.positive.le⟩

theorem lipschitz (j : σ) : LipschitzWith (modulus T) (P.value j) := by
  apply local_to_global
  intro x
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ piece T i → x ∈ piece T i := by
    apply eventually_all.mpr
    intro i
    by_cases hx : x ∈ piece T i
    · exact Eventually.of_forall fun _ _ => hx
    filter_upwards [(compact_piece T i).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact fun h => (hy h).elim
  have h₂ : ∀ᶠ y in 𝓝 x, y ∉ body T → x ∉ interior (body T) := by
    by_cases hx : x ∈ interior (body T)
    · filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact fun h => (h (interior_subset hy)).elim
    exact Eventually.of_forall fun _ _ => hx
  filter_upwards [h₁,h₂] with y hy h
  by_cases hb : y ∈ body T
  · obtain ⟨i,hi⟩ := cell hb
    exact P.on_cell i j (hy i hi) hi
  rw [P.vanish j (show y ∉ interior (body T) from fun m => hb (interior_subset m)),P.vanish j (h hb),dist_self]
  exact mul_nonneg (modulus T).coe_nonneg dist_nonneg

#print axioms lipschitz

end Shapes

end NonLocalLib.Application.I6.Graded.Fifth

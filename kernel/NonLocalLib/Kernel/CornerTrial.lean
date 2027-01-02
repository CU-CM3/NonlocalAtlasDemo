module

public import NonLocalLib.Kernel.CornerInterface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The combined nodal basis

On the full polygon the basis is continuous. It is affine on every
closed simplex and vanishes on every cell not incident to its node.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m n : ℕ} {c : Piece m n} {p z : Plane}

theorem trial_cell_cont (v : Label m n) (c : Piece m n) :
    ContinuousOn (trial v) (part c) := by
  rcases c with c|q
  · have hc : ContinuousOn (cap v) (region c) := by
      rcases v with i|e
      · exact interpolate_cell_continuous _ c
      exact continuous_const.continuousOn
    exact hc.congr fun _ hp => on_cap v (inside_unit hp)
  have hc : Continuous (lattice v) := by
    unfold lattice
    split
    · exact tent_continuous _
    exact continuous_const
  exact hc.continuousOn.congr fun _ hp => on_grid v (q:=q) hp

theorem trial_continuous (hm : 1 ≤ m) (v : Label m n) :
    ContinuousOn (trial v) (tile .tip m) := by
  rw [← union_parts hm n]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun c => (part_compact c).isClosed) (trial_cell_cont v)

theorem trial_measurable (hm : 1 ≤ m) (v : Label m n) : Measurable (trial v) := by
  have h : ContinuousOn (trial v) (tile .tip m)ᶜ :=
    (continuous_const (y:=(0:ℝ))).continuousOn.congr fun _ hp => trial_out hm v hp
  simpa only [piecewise_same] using
    (trial_continuous hm v).measurable_piecewise h (tile_closed .tip m).measurableSet

theorem trial_affine (v : Label m n) (hp : p ∈ part c) (hz : z ∈ part c)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    trial v ((1-t) • p + t • z) = (1-t)*trial v p + t*trial v z := by
  have ha := sub_nonneg.mpr h1
  have he := sub_add_cancel (1:ℝ) t
  have h := part_convex c hp hz ha ht he
  rcases c with c|q
  · rw [on_cap _ (inside_unit (c:=c) h),on_cap _ (inside_unit (c:=c) hp),
      on_cap _ (inside_unit (c:=c) hz)]
    rcases v with i|e
    · exact interpolate_affine _ (c:=c) hp hz ht h1
    simp [cap]
  rw [on_grid _ (q:=q) h,on_grid _ (q:=q) hp,on_grid _ (q:=q) hz]
  unfold lattice
  split
  · next hv => exact tent_affine (grid_label hv) (q:=q) hp hz ha ht he
  ring

theorem trial_off {v : Label m n} (h : v ∉ labels c) (hp : p ∈ part c) :
    trial v p = 0 := by
  rcases c with c|q
  · rw [on_cap _ (inside_unit (c:=c) hp)]
    rcases v with i|e
    · exact basis_off (c:=c) (i:=i) (fun he => h (c_mem.mpr he)) hp
    rfl
  rw [on_grid _ (q:=q) hp,lattice]
  split
  · next hv =>
      exact tent_vanish (grid_label hv) (q:=q) hp (fun he => h (q_mem.mpr ⟨hv,he⟩))
  rfl

#print axioms trial_continuous
#print axioms trial_affine
#print axioms trial_off

end NonLocalLib.Kernel.Corner.Grid

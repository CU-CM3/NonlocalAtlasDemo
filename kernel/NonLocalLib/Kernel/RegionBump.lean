module

public import NonLocalLib.Kernel.RegionInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arbitrarily small nonzero smooth Neumann fields

We use the actual unit ball and its Lebesgue measure. A plateau of
positive volume certifies that each L² field is nonzero, even when the
radius of its support is very small.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open scoped ContDiff

variable {D : Region d}

namespace Interior

theorem small (d : ℕ) {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    ∃ f : Interior (ballRegion d), tsupport f.fn ⊆ closedBall 0 r ∧ 0 < ‖f.field‖ := by
  let b : ContDiffBump (0 : Ambient d) := ⟨r/2,r,by positivity,by linarith⟩
  let f : Interior (ballRegion d) :=
    ⟨b,b.contDiff,b.hasCompactSupport,by rw [b.tsupport_eq]; exact closedBall_subset_ball hs⟩
  refine ⟨f,?_,?_⟩
  · change tsupport (⇑b) ⊆ _
    rw [b.tsupport_eq]
  apply norm_pos_iff.mpr
  intro hz
  have he := f.ae
  rw [hz] at he
  let s : Set (Ambient d) := ball 0 (r/2)
  have hin : s ⊆ (ballRegion d).domain := ball_subset_ball (by linarith)
  have hp : 0 < vol (ballRegion d) s := by
    rw [vol,Measure.restrict_apply isOpen_ball.measurableSet,inter_eq_left.mpr hin]
    exact measure_ball_pos _ _ (by positivity)
  have hz' : ∀ᵐ x ∂vol (ballRegion d), x ∉ s := by
    filter_upwards [he,Lp.coeFn_zero ℝ 2 (vol (ballRegion d))] with x hx hy
    intro h
    have h₁ : f.fn x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall h)
    rw [hy,h₁] at hx
    exact zero_ne_one hx
  exact hp.ne' (by simpa using ae_iff.mp hz')

end Interior

end NonLocalLib.Kernel.RegionField

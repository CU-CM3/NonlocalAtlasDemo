module

public import NonLocalLib.Application.F5SlabMoving
public import NonLocalLib.Application.F5SlabContact
public import NonLocalLib.Application.F5SlabTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the sharp planar lower bound at every interface point
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem Approx.tangent_lower [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E) (hu : ‖e‖ = 1)
    (hr : 0 < r) (ho : closedBall x r ⊆ Ω) (hx : x ∈ frontier E)
    (hp : 0 < dist y x) (hc : ball y (dist y x) ⊆ E) :
    flatCost e ≤ m.ratioArea x r := by
  by_contra! h
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr h)
  obtain ⟨δ,hd,hδ⟩ := flat_threshold (n:=n) hε
  obtain ⟨v,hv,s,hs,hf⟩ := tangent_flat m he hrep hr ho hp hc hd
  have hb := hrep x (ho (mem_closedBall_self hr.le)) hx
  have hh := hδ m he hv hs.1 ((closedBall_subset_closedBall hs.2).trans ho) hb hf
  rw [flatCost_eq hv hu] at hh
  linarith [(abs_le.mp hh).1,m.ratio_mono he hs.1 hs.2 ho]

theorem Approx.sharp_lower [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E) (hu : ‖e‖ = 1)
    (hr : 0 < r) (ho : closedBall x r ⊆ Ω) (hx : x ∈ frontier E) :
    flatCost e ≤ m.ratioArea x r := by
  refine le_trans ?_ (m.ratio_mono he (half_pos hr) (by linarith) ho)
  by_contra! h
  have hb := hrep x (ho (mem_closedBall_self hr.le)) hx
  have hh : ∀ᶠ z in 𝓝 x, m.ratioArea z (r/2) < flatCost e :=
    (m.ratio_cont (half_pos hr)).continuousAt.eventually_lt continuousAt_const h
  obtain ⟨δ,hd,hs⟩ := Metric.eventually_nhds_iff_ball.mp hh
  let d := min (δ/2) (r/8)
  have hd' : 0 < d := by unfold d; positivity
  have hl : d ≤ r/8 := min_le_right _ _
  obtain ⟨z,hz,hz',y,hy,hc⟩ := tangent_exists m he hrep hb hd'
    ((closedBall_subset_closedBall (by linarith)).trans ho)
  have hi : closedBall z (r/2) ⊆ Ω := by
    intro w hw
    exact ho (mem_closedBall.mpr
      (by linarith [mem_closedBall.mp hw,dist_triangle w z x,mem_ball.mp hz]))
  exact (not_lt.mpr (m.tangent_lower he hrep hu (half_pos hr) hi hz' hy hc))
    (hs z (mem_ball.mpr (by linarith [mem_ball.mp hz,show d ≤ δ/2 from min_le_left _ _])))

#print axioms Approx.sharp_lower

end NonLocalLib.Application.F5.ClassicalArea

module

public import NonLocalLib.Application.H4FifthInteriorCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Fourth-order uniqueness using the interior derivative estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable [SecondCountableTopology D] [ν.IsOpenPosMeasure] {y : C(D,ℝ)}

namespace Input

variable (h : Input B φ μ g y)

-- claim: H4-t4-1@1
/-- The two Green identities and the interior derivative estimate
suffice to identify any fourth-order competitor. The projection
commutes with the time derivative by dominated convergence. -/
theorem interior_fourth (H : Stable P U (1/2)) (q : Interior ν (1/2) u d)
    (hz : ∀ z, u (0,z) = g z)
    (he : ∀ n s, 0 < s → (∫ z, φ n z * d (s,z) ∂ν) =
      (1/√(π*s)) * (∫ z, φ n z * y z ∂ν) + μ n ^ 2 * (∫ z, φ n z * u (s,z) ∂ν))
    (ht : 0 < t) (z : D) : u (t,z) = h.data.solution P U (t,z) := by
  obtain ⟨x,hx,hj⟩ := projected_curve q t
  suffices x = (h.wave H).state t from (hx z).symm.trans (DFunLike.congr_fun this z)
  apply complete B
  intro n
  rw [h.modes.integral n x,← hj (φ n)]
  let w := testValue ν (φ n) u
  let l := testValue ν (φ n) d
  let v := fun r => coefficient B n ((h.wave H).state r)
  let e := fun r => coefficient B n ((h.wave H).velocity r)
  have hq := q.time H.order (φ n)
  have h₀ : w 0 = v 0 := by
    unfold v
    rw [h.initial H,h.modes.integral]
    simp only [w,testValue,hz]
  have hc : Continuous v := (coefficient B n).continuous.comp (h.wave H).state_curve.cont
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt v (e s) s :=
    (coefficient B n).hasFDerivAt.comp_hasDerivAt s
      (((h.wave H).time H.order.1).derivative _ hs)
  apply sub_eq_zero.mp
  refine vanish (z:=fun s => w s-v s) (k:=μ n^2)
    (hq.state.cont.sub hc) (sub_eq_zero.mpr h₀) ?_ ht
  intro s hs
  have hw : HasDerivAt w (l s) s := hq.derivative s hs
  have hl : l s = (1/√(π*s)) * coefficient B n y + μ n ^ 2 * w s := by
    rw [h.modes.integral]
    exact he n s hs
  have hv : e s = (1/√(π*s)) * coefficient B n y + μ n ^ 2 * v s :=
    h.four_tests H n s hs
  have h' := hw.sub (hd _ hs)
  rw [hl,hv,add_sub_add_left_eq_sub,← mul_sub] at h'
  exact h'

#print axioms interior_fourth

end Input
end Unique

end NonLocalLib.Application.H4.Fifth

module

public import NonLocalLib.Application.H4FifthInteriorFubini
public import NonLocalLib.Application.H4FifthPayoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Fractional uniqueness allowing only interior time derivatives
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

omit [ν.IsOpenPosMeasure] [SecondCountableTopology D] [BorelSpace D] [CompactSpace D] [IsFiniteMeasure ν] in
theorem projected_curve (q : Interior ν β u d) (t : ℝ) :
    ∃ x : C(D,ℝ), (∀ z, x z = u (t,z)) ∧ ∀ ψ : C(D,ℝ),
      testValue ν ψ u t = ∫ z, ψ z * x z ∂ν := by
  let x : C(D,ℝ) := ⟨fun z => u (t,z),q.state.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨x,fun _ => rfl,fun _ => rfl⟩

-- claim: H4-t3-1@1
/-- The interior growth class of p. 987 suffices for the time part
of the Green-test uniqueness argument. Spatial null sets in the
time derivative estimate are allowed. -/
theorem interior_unique (H : Stable P U β) (q : Interior ν β u d)
    (hz : ∀ z, u (0,z) = g z) (he : green β μ ν φ u d)
    (ht : 0 < t) (z : D) : u (t,z) = h.data.solution P U (t,z) := by
  obtain ⟨x,hx,hj⟩ := projected_curve q t
  suffices x = (h.wave H).state t from (hx z).symm.trans (DFunLike.congr_fun this z)
  apply complete B
  intro n
  rw [h.modes.integral n x,← hj (φ n)]
  let w := testValue ν (φ n) u
  let l := testValue ν (φ n) d
  have hq := q.time H.order (φ n)
  have hf : ∀ r > 0, conv (kernel β) l r = -μ n * w r := by
    intro r hr
    exact (q.testing H.order (φ n) hr).trans (he n r hr)
  have h₀ : w 0 = coefficient B n ((h.wave H).state 0) := by
    rw [h.initial H,h.modes.integral]
    simp only [w,testValue,hz]
  refine H6Laplace.unique hq.state.good (probe_good (coefficient B n) (h.wave H).state_curve.good)
    hq.state.cont ((coefficient B n).continuous.comp (h.wave H).state_curve.cont) ?_ ht
  intro a ha
  have hl : lap a (conv (kernel β) l) = -μ n * lap a w := by
    rw [← smul_eq_mul,← scale_lap (-μ n)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [weighted,weighted,hf r hr,smul_eq_mul (-μ n)]
  unfold w at h₀ hl
  rw [caputo_symbol hq.state hq.field hq.derivative H.order.2 a ha,
    smul_eq_mul,smul_eq_mul,h₀] at hl
  rw [probe_lap (coefficient B n) (h.wave H).state_curve.good ha]
  apply mul_left_cancel₀ (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha β)
    (h.data.nonneg n)).ne'
  rw [characteristic H.order.2 ((h.wave H).time H.order.1)
    ((h.test_class H).equation H.order) n ha]
  linarith

#print axioms interior_unique

end Input
end Unique

end NonLocalLib.Application.H4.Fifth

module

public import NonLocalLib.Application.H3FifthSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An increment bound under independence

Write the transformed decrease as X − Y = X D. When X and D are
independent and D is nonnegative, X has nonnegative covariance with
the decrease. Consequently the growth of variance is bounded by the
mean squared change.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y D : Ω → ℝ}

theorem change_bound (hx : UnitVal X) (hy : UnitVal Y) (hd : UnitVal D)
    (hi : IndepFun X D P) (hxy : ∀ ω, X ω - Y ω = X ω * D ω) :
    spread P Y - spread P X ≤ ∫ ω, (X ω - Y ω)^2 ∂P := by
  have h₁ : (∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P) = (∫ ω, X ω ∂P) * ∫ ω, D ω ∂P := by
    rw [← integral_sub (hx.int P) (hy.int P)]
    simp_rw [hxy]
    exact hi.integral_mul_eq_mul_integral hx.meas.aestronglyMeasurable
      hd.meas.aestronglyMeasurable
  have h₂ : (∫ ω, X ω ^ 2 * D ω ∂P) =
      (∫ ω, X ω ^ 2 ∂P) * ∫ ω, D ω ∂P := by
    have hsq : IndepFun (fun ω => X ω ^ 2) D P :=
      hi.comp (show Measurable (fun x : ℝ => x ^ 2) from measurable_id.pow_const 2) measurable_id
    exact hsq.integral_mul_eq_mul_integral hx.power.meas.aestronglyMeasurable
      hd.meas.aestronglyMeasurable
  have h₃ : ∀ ω, (X ω - Y ω)^2 = (Y ω ^ 2 - X ω ^ 2) +
      2 * (X ω ^ 2 * D ω) := by
    intro ω
    nlinarith only [congrArg (fun a : ℝ => 2 * X ω * a) (hxy ω)]
  have ha : Integrable (fun ω => Y ω ^ 2 - X ω ^ 2) P :=
    (hy.power.int P).sub (hx.power.int P)
  have hb := ((hx.power.mul hd).int P).const_mul (2:ℝ)
  simp_rw [h₃]
  rw [integral_add ha hb, integral_sub (hy.power.int P) (hx.power.int P),
    integral_const_mul,h₂]
  have hp : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg fun ω => (hd.bound ω).1
  have hX := mul_nonneg (hx.nonneg P) hp
  unfold spread at *
  nlinarith only [hX, congrArg (fun a : ℝ => 2 * (∫ ω, X ω ∂P) * a) h₁,
    sq_nonneg ((∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P))]

#print axioms change_bound

end NonLocalLib.Application.H3.Dependence

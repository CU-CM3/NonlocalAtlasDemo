module

public import NonLocalLib.Application.P10ContinueDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise formulas for the microscopic and effective generators
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem on_micro (e : ℝ) (u : V) :
    ∀ᵐ x ∂μ, D.atScale P hp e u x = ∫ t in Ω, D.K x t *
      (D.θ t (P.phase e t) * u t - D.θ x (P.phase e x) * u x) ∂m := by
  let Q := D.fastMedium _ (P.phase_cont e).stronglyMeasurable
  let v := Q.applyLp u
  have hv : ⇑v =ᵐ[μ] fun x => D.θ x (P.phase e x) * u x := Q.coe u
  filter_upwards [Lp.coeFn_sub (D.kernel_bound.op hp v) (D.loss.applyLp v),
    D.kernel_bound.op_apply hp v,D.loss.coe v,hv,(D.kernel_bound.integral_lp hp v).1]
    with x hx hg hl hq hi
  change (D.kernel_bound.op hp v - D.loss.applyLp v : V) x = _
  rw [hx,Pi.sub_apply,hg,hl]
  change kernel μ D.K v x - D.mass x * v x = _
  have im : Integrable (D.K x) μ :=
    (integrable_norm_iff (D.kernel_bound.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mp (D.kernel_bound.row x).1
  rw [kernel,mass,←integral_mul_const,←integral_sub hi (im.mul_const _)]
  apply integral_congr_ae
  filter_upwards [hv] with t ht
  rw [ht,hq,mul_sub]

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y] [AddCommGroup Y]
    [ν.IsAddLeftInvariant] [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
theorem on_effective (u : U) :
    ∀ᵐ x ∂μ, ∀ y, D.effective ν hp u x y = ∫ t in Ω, D.K x t *
      ((∫ w, D.θ t w * u t w ∂ν) - D.θ x y * u x y) ∂m := by
  let v := D.medium.applyLp u
  let w := avg μ ν v
  let l := D.kernel_bound.op hp w
  have hv : ⇑v =ᵐ[μ] fun x => D.θ x * u x := D.medium.coe u
  have hw : ⇑w =ᵐ[μ] fun x => ∫ y, D.θ x y * u x y ∂ν := by
    filter_upwards [avg_coe ν v,hv] with x hx hx'
    rw [hx,hx']
    rfl
  have hg : ⇑(D.gain ν hp v) =ᵐ[μ] fun x => ContinuousMap.const Y (kernel μ D.K w x) := by
    filter_upwards [(constant μ Y).coe l,D.kernel_bound.op_apply hp w] with x hx ht
    change lift p μ Y l x = ContinuousMap.const Y (l x) at hx
    change lift p μ Y l x = _
    rw [hx,show l x = _ from ht]
  filter_upwards [Lp.coeFn_sub (D.gain ν hp v) (D.slowLoss.applyLp v),hg,
    D.slowLoss.coe v,hv,(D.kernel_bound.integral_lp hp w).1] with x hx hh hl hq hi y
  change (D.gain ν hp v - D.slowLoss.applyLp v : U) x y = _
  rw [hx,Pi.sub_apply,hh,hl]
  change kernel μ D.K w x - D.mass x * v x y = _
  have im : Integrable (D.K x) μ :=
    (integrable_norm_iff (D.kernel_bound.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mp (D.kernel_bound.row x).1
  rw [kernel,mass,←integral_mul_const,←integral_sub hi (im.mul_const _)]
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht,hq,mul_sub]
  rfl

end Coeff

end NonLocalLib.Application.P10.Periodic

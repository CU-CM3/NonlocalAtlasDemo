module

public import NonLocalLib.Application.P10FurtherProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The effective generator on all Lᵖ(Ω × Y) fields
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
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]


namespace Coeff
variable {J : Type*} [MetricSpace J] [CompactSpace J]
    [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν]

local notation "π₀" => μ.prod ν
local notation "U" => Lp C(J,ℝ) p μ
local notation "V" => Lp ℝ p π₀

variable {B : ℝ} (D : Coeff μ J C B) [IsFiniteMeasure μ] (hp : p ≠ ∞)

def cellGain := (D.kernel_bound.product ν).op hp

def cellLoss := times π₀ (fun z : S × J => D.mass z.1)
  (D.kernel_bound.measurable.stronglyMeasurable.integral_prod_right'.comp_measurable measurable_fst)
  D.kernel_bound.positive.le (Eventually.of_forall fun z => D.degree z.1)

def coefficient := times π₀ (fun z : S × J => D.θ z.1 z.2)
  (diagonal_meas (D.measurable.comp_measurable measurable_fst) measurable_snd.stronglyMeasurable)
  D.pos ((Measure.quasiMeasurePreserving_fst.ae D.bounded).mono fun z hz =>
    ((D.θ z.1).norm_coe_le_norm _).trans hz)

def generator : V →L[ℝ] V :=
  (D.cellGain ν hp - (D.cellLoss ν).applyLp).comp (D.coefficient ν).applyLp

def adjointGenerator : U →L[ℝ] U :=
  D.medium.applyLp.comp (D.gain ν hp - D.slowLoss.applyLp)

omit [BorelSpace J] in
theorem cellGain_apply (u : V) :
    ⇑(D.cellGain ν hp u) =ᵐ[π₀] fun z => ∫ x, D.K z.1 x * (∫ y, u (x,y) ∂ν) ∂μ := by
  have h := D.kernel_bound.product ν
  filter_upwards [h.op_apply hp u,(h.integral_lp hp u).1] with z hz hi
  change D.cellGain ν hp u z = _ at hz
  rw [hz,kernel,integral_prod _ hi]
  simp only [productKernel,integral_const_mul]

theorem formula (u : V) :
    ⇑(D.generator ν hp u) =ᵐ[π₀] fun z =>
      (∫ x, D.K z.1 x * (∫ y, D.θ x y * u (x,y) ∂ν) ∂μ) -
        D.mass z.1 * (D.θ z.1 z.2 * u z) := by
  let v := (D.coefficient ν).applyLp u
  have hv : ⇑v =ᵐ[π₀] fun z => D.θ z.1 z.2 * u z := (D.coefficient ν).coe u
  filter_upwards [Lp.coeFn_sub (D.cellGain ν hp v) ((D.cellLoss ν).applyLp v),
    D.cellGain_apply ν hp v,(D.cellLoss ν).coe v,hv] with z hz hg hm hn
  change (D.cellGain ν hp v - (D.cellLoss ν).applyLp v : V) z = _
  rw [hz,Pi.sub_apply,hg,hm,hn]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with x hx
  exact congrArg (D.K z.1 x * ·) (integral_congr_ae hx)

end Coeff

end NonLocalLib.Application.P10.Periodic

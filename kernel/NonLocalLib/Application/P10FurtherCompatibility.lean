module

public import NonLocalLib.Application.P10FurtherGenerator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatibility of averaging and multiplication with the test space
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

theorem include_gain (u : U) :
    D.cellGain ν hp (includeTest ν μ u) = includeTest ν μ (D.gain ν hp u) := by
  let v := avg μ ν u
  let l := D.kernel_bound.op hp v
  have hg : ⇑(D.gain ν hp u) =ᵐ[μ] fun x => ContinuousMap.const J (kernel μ D.K v x) := by
    filter_upwards [(constant μ J).coe l,D.kernel_bound.op_apply hp v] with x hx ht
    change lift p μ J l x = ContinuousMap.const J (l x) at hx
    change lift p μ J l x = _
    rw [hx,show l x = _ from ht]
  apply Lp.ext
  filter_upwards [D.cellGain_apply ν hp (includeTest ν μ u),includeTest_apply ν (D.gain ν hp u),
    Measure.quasiMeasurePreserving_fst.ae hg] with z hz hw he
  rw [hz,hw,he]
  change _ = kernel μ D.K (avg μ ν u) z.1
  apply integral_congr_ae
  filter_upwards [avg_coe ν u,Measure.ae_ae_of_ae_prod (includeTest_apply ν u)] with x hx hi
  rw [hx]
  exact congrArg (D.K z.1 x * ·) (integral_congr_ae hi)

theorem include_loss (u : U) :
    (D.cellLoss ν).applyLp (includeTest ν μ u) = includeTest ν μ (D.slowLoss.applyLp u) := by
  apply Lp.ext
  filter_upwards [(D.cellLoss ν).coe (includeTest ν μ u),includeTest_apply ν (D.slowLoss.applyLp u),
    Measure.quasiMeasurePreserving_fst.ae (D.slowLoss.coe u),includeTest_apply ν u]
    with z hz hw he hi
  rw [hz,hw,he,hi]
  rfl

omit [IsFiniteMeasure μ] in
theorem include_medium (u : U) :
    (D.coefficient ν).applyLp (includeTest ν μ u) = includeTest ν μ (D.medium.applyLp u) := by
  apply Lp.ext
  filter_upwards [(D.coefficient ν).coe (includeTest ν μ u),includeTest_apply ν (D.medium.applyLp u),
    Measure.quasiMeasurePreserving_fst.ae (D.medium.coe u),includeTest_apply ν u]
    with z hz hw he hi
  rw [hz,hw,he,hi]
  rfl

theorem clm_sub_apply {A B' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] (f g : A →L[ℝ] B') (a : A) :
    (f-g) a = f a - g a := rfl

theorem limit_adjoint (hq : q ≠ ∞) (hs : ∀ s t, D.K s t = D.K t s)
    (u : V) (v : Lp C(J,ℝ) q μ) :
    cellPair ν μ p q (D.generator ν hp u) v =
      cellPair ν μ p q u (D.adjointGenerator ν hq v) := by
  change pair π₀ p q (D.generator ν hp u) (includeTest ν μ v) =
    pair π₀ p q u (includeTest ν μ (D.adjointGenerator ν hq v))
  simp only [generator,adjointGenerator,ContinuousLinearMap.comp_apply,
    clm_sub_apply,map_sub]
  rw [show pair π₀ p q (D.cellGain ν hp ((D.coefficient ν).applyLp u)) (includeTest ν μ v) =
      pair π₀ p q ((D.coefficient ν).applyLp u) (D.cellGain ν hq (includeTest ν μ v)) from
    (D.kernel_bound.product ν).adjoint hp hq (fun z w => hs z.1 w.1) _ _]
  rw [D.include_gain ν hq]
  have hl (x : V) (y : Lp ℝ q π₀) :
      pair π₀ p q ((D.cellLoss ν).applyLp x) y =
        pair π₀ p q x ((D.cellLoss ν).applyLp y) := by
    unfold cellLoss
    apply mul_adjoint
  have hm (x : V) (y : Lp ℝ q π₀) :
      pair π₀ p q ((D.coefficient ν).applyLp x) y =
        pair π₀ p q x ((D.coefficient ν).applyLp y) := by
    unfold coefficient
    apply mul_adjoint
  rw [hl,D.include_loss ν,hm,hm,D.include_medium ν,D.include_medium ν]

end Coeff

end NonLocalLib.Application.P10.Periodic

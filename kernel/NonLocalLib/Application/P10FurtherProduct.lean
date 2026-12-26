module

public import NonLocalLib.Application.P10FurtherAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding periodic tests in the product space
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


variable {J : Type*} [MetricSpace J] [CompactSpace J]
    [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν]

local notation "π₀" => μ.prod ν
local notation "U" => Lp C(J,ℝ) p μ
local notation "V" => Lp ℝ p π₀

def includeTest (μ : Measure S) : Lp C(J,ℝ) p μ →L[ℝ] Lp ℝ p (μ.prod ν) :=
  (sample (μ.prod ν) Prod.snd measurable_snd.stronglyMeasurable).applyLp.comp
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap

theorem includeTest_apply (u : U) :
    ⇑(includeTest ν μ u) =ᵐ[π₀] fun z => u z.1 z.2 := by
  let v := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) u
  filter_upwards [(sample (μ.prod ν) Prod.snd measurable_snd.stronglyMeasurable).coe v,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_fst (ν := ν))] with z hz hv
  change includeTest ν μ u z = v z z.2 at hz
  change v z = u z.1 at hv
  rw [hz,hv]

def cellPair (μ : Measure S) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Lp ℝ p (μ.prod ν) →L[ℝ] Lp C(J,ℝ) q μ →L[ℝ] ℝ :=
  ((pair (μ.prod ν) p q).flip.comp (includeTest ν μ)).flip

theorem cellPair_eq [IsFiniteMeasure μ] (u : V) (v : Lp C(J,ℝ) q μ) :
    cellPair ν μ p q u v = ∫ x, ∫ y, u (x,y) * v x y ∂ν ∂μ := by
  let g := fun z : S × J => u z * v z.1 z.2
  have he : (fun z => u z * includeTest ν μ v z) =ᵐ[π₀] g := by
    filter_upwards [includeTest_apply ν v] with z hz
    rw [hz]
  have hi : Integrable g π₀ :=
    ((Lp.memLp u).integrable_mul (Lp.memLp (includeTest ν μ v))).congr he
  exact (pair_eq _ _).trans ((integral_congr_ae he).trans (integral_prod _ hi))

variable [IsFiniteMeasure μ]

def productKernel (k : S → S → ℝ) (z w : S × J) := k z.1 w.1

omit [CompactSpace J] [BorelSpace J] [MetricSpace J] [SecondCountableTopology J] in
theorem Bound.product (h : Bound μ k C) :
    Bound (μ.prod ν) (productKernel k) C := by
  refine ⟨h.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)),h.positive,?_,?_⟩
  · intro z
    refine ⟨measurePreserving_fst.integrable_comp_of_integrable (h.row z.1).1,?_⟩
    rw [show (∫ w : S × J, |productKernel k z w| ∂π₀) =
      (∫ y, |k z.1 y| ∂μ) by simpa [productKernel] using
        (integral_fun_fst (μ := μ) (ν := ν) (fun y => |k z.1 y|))]
    exact (h.row z.1).2
  · intro w
    refine ⟨measurePreserving_fst.integrable_comp_of_integrable (h.column w.1).1,?_⟩
    rw [show (∫ z : S × J, |productKernel k z w| ∂π₀) =
      (∫ x, |k x w.1| ∂μ) by simpa [productKernel] using
        (integral_fun_fst (μ := μ) (ν := ν) (fun x => |k x w.1|))]
    exact (h.column w.1).2

end NonLocalLib.Application.P10.Periodic

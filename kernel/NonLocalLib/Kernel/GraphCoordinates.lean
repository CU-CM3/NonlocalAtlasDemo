module

public import NonLocalLib.Kernel.EmpiricalEnergy
public import NonLocalLib.Kernel.SampleSpectrum
public import NonLocalLib.Kernel.WeightedLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Isometry of the empirical and transported scalar products -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Module VariationalSpectrum GraphOperator

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {F : ℕ → (X → ℝ) → ℝ} {G : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}
variable {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {x : I → X} {n : ℕ}

/-- Coordinates are normalized for the empirical measure. -/
def coords (x : I → X) (v : X → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => v (x i) / Real.sqrt (Fintype.card I)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [SecondCountableTopology X]
    [BorelSpace X] [MetricSpace X] [MeasurableSpace X] in
theorem coords_onto (hx : Function.Injective x) : Function.Surjective (coords x) := by
  intro u
  have h : 0 < Real.sqrt (Fintype.card I) := by positivity
  refine ⟨fun t => u (Function.invFun x t) * Real.sqrt (Fintype.card I),?_⟩
  ext i
  change u (Function.invFun x (x i)) * _ / _ = u i
  rw [Function.leftInverse_invFun hx i,mul_div_cancel_right₀ _ h.ne']

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] [Nonempty I] in
theorem graph_inner (S : Sampling μ ν ε) (F : ℕ → (X → ℝ) → ℝ)
    (H : MeasurePreserving x (equalMass I) (ν n)) (u v : X → ℝ) :
    ⟪(graphForm S F n).lift u,(graphForm S F n).lift v⟫ = ⟪coords x u,coords x v⟫ := by
  have hu := S.finite_mem n u
  have hv := S.finite_mem n v
  have hm := hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  rw [L2.inner_def]
  calc
    _ = ∫ t, (u*v) (S.move n t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hu.comp_measurePreserving (S.push n)).coeFn_toLp,
        (hv.comp_measurePreserving (S.push n)).coeFn_toLp] with t ht ht'
      rw [Real.inner_apply]
      exact congrArg₂ (· * ·) ht ht'
    _ = ∫ t, (u*v) t ∂ν n := by
      rw [← (S.push n).map_eq,integral_map (S.push n).measurable.aemeasurable
        (by rw [(S.push n).map_eq]; exact hm)]
    _ = _ := by
      rw [← H.map_eq,integral_map H.measurable.aemeasurable (by rw [H.map_eq]; exact hm)]
      rw [equalMass,integral_smul_measure,integral_count,ENNReal.toReal_inv,
        ENNReal.toReal_natCast,smul_eq_mul,Finset.mul_sum,PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply]
      change _ * (u (x i) * v (x i)) = u (x i) / Real.sqrt (Fintype.card I) *
        (v (x i) / Real.sqrt (Fintype.card I))
      rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity),div_eq_inv_mul]

#print axioms coords_onto
#print axioms graph_inner
end NonLocalLib.Kernel.RadialGraph

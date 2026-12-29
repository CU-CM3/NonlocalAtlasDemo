module
public import NonLocalLib.Kernel.MovingObservation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observation under an absolutely continuous sampling measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

theorem Tested.ac_test [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u) (x : E) (ht : ∀ n, 0 < t n) (hr : 0 < r)
    (hv : Tendsto t atTop (𝓝 r))
    (ha : μ ≪ volume) (hg : Integrable G μ) :
    CauchySeq (fun n => ∫ ξ, ⟪u n (x+t n • ξ),G ξ⟫ ∂μ) := by
  have hf := μ.withDensity_rnDeriv_eq volume ha
  have hi : Integrable G (volume.withDensity (μ.rnDeriv volume)) := hf.symm ▸ hg
  have hi' := (integrable_withDensity_iff_integrable_smul'
    (μ.measurable_rnDeriv volume) (μ.rnDeriv_lt_top volume)).mp hi
  have h := hw.integrable_test hU hz hu hM hb x ht hr hv hi'
  convert h using 1
  funext n
  conv_lhs => rw [← hf]
  rw [integral_withDensity_eq_integral_toReal_smul
    (μ.measurable_rnDeriv volume) (μ.rnDeriv_lt_top volume)]
  simp only [observed,real_inner_smul_right,smul_eq_mul]

theorem vector_cauchy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (v : ℕ → F) (hv : ∀ y, CauchySeq fun n => ⟪y,v n⟫) :
    CauchySeq v := by
  let b := stdOrthonormalBasis ℝ F
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hv (b i))
  have h : Tendsto v atTop (𝓝 (∑ i, g i • b i)) := by
    refine (tendsto_finsetSum _ (fun i _ => (hg i).smul (tendsto_const_nhds
      (x := b i)))).congr' (.of_forall fun n => ?_)
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr (v n)
  exact h.cauchySeq

#print axioms Tested.ac_test
#print axioms vector_cauchy

end NonLocalLib.Kernel.Observation

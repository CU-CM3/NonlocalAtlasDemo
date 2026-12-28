module

public import NonLocalLib.Kernel.SobolevCut
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Sequential compactness of images from weak tests

Use sequential Banach–Alaoglu and the Riesz representation of a Hilbert
space. The image of the ball itself will be compact.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

theorem weak_ball (u : ℕ → Data E) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ x : Data E, ‖x‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : Data E, Tendsto (fun i => inner ℂ y (u (φ i))) atTop (𝓝 (inner ℂ y x)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let L := InnerProductSpace.toDual ℂ (Data E)
  let z : ℕ → WeakDual ℂ (Data E) := fun i => StrongDual.toWeakDual (L (u i))
  have h : ∀ i, z i ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ (Data E)) 1 := by
    intro i
    change L (u i) ∈ Metric.closedBall (0 : StrongDual ℂ (Data E)) 1
    rw [Metric.mem_closedBall,dist_zero_right,L.norm_map]
    exact hu i
  obtain ⟨w,hw,φ,hφ,he⟩ := (WeakDual.isSeqCompact_closedBall ℂ (Data E)
    (0 : StrongDual ℂ (Data E)) 1) h
  let x := L.symm (WeakDual.toStrongDual w)
  refine ⟨x,?_,φ,hφ,?_⟩
  · rwa [show ‖x‖ = ‖WeakDual.toStrongDual w‖ from L.symm.norm_map _,
      ← dist_zero_right,← Metric.mem_closedBall]
  intro y
  have hv := WeakDual.tendsto_iff_forall_eval_tendsto.mp he y
  have heq : inner ℂ x y = w y := by
    change L (L.symm (WeakDual.toStrongDual w)) y = _
    rw [L.apply_symm_apply]
    rfl
  have hc : Tendsto (fun i => inner ℂ (u (φ i)) y) atTop (𝓝 (inner ℂ x y)) := by
    rw [heq]
    exact hv
  have t : Tendsto (fun i => conj (inner ℂ (u (φ i)) y)) atTop
      (𝓝 (conj (inner ℂ x y))) := hc.star
  simpa only [inner_conj_symm] using t

#print axioms weak_ball

end NonLocalLib.Kernel.FractionalObservation

module
public import NonLocalLib.Kernel.ObservedScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing a single subsequence at all centres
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

/-- Convergence tested only against bounded continuous fields on the body. -/
def Tested (U : Set E) (u : ℕ → E → F) : Prop :=
  ∀ b : E → F, Continuous b → (∃ C, ∀ y, ‖b y‖ ≤ C) →
    ∃ z : ℝ, Tendsto (fun n => ∫ y in U, ⟪u n y,b y⟫) atTop (𝓝 z)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem tested_of_weak [IsFiniteMeasure (volume.restrict U)]
    {v : ℕ → Lp F 2 (volume.restrict U)} {z : Lp F 2 (volume.restrict U)}
    (hv : ∀ n, u n =ᵐ[volume.restrict U] ⇑(v n))
    (hw : ∀ y, Tendsto (fun n => ⟪v n,y⟫) atTop (𝓝 ⟪z,y⟫)) :
    Tested U u := by
  intro b h ⟨C,hC⟩
  have hb : MemLp b 2 (volume.restrict U) :=
    MemLp.of_bound h.measurable.aestronglyMeasurable C (.of_forall hC)
  refine ⟨_,(hw (hb.toLp b)).congr' (.of_forall fun n => ?_)⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv n,hb.coeFn_toLp] with x hx he
  rw [hx,he]

#print axioms tested_of_weak

end NonLocalLib.Kernel.Observation

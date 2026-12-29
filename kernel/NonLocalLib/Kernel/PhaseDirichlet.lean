module
public import NonLocalLib.Kernel.PhaseProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extension from the weak Dirichlet identity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℕ} {U : Set E}
    {u v : E → ℝ} {G F : E → E} {h ε η : ℝ}

/-- Zero boundary data in the integration by parts formulation. Tests
are ambient, including those meeting the boundary. The value and its
weak gradient on U are extended by zero in the conclusion. -/
structure ZeroTrace (U : Set E) (u : E → ℝ) (G : E → E) : Prop where
  meas : Measurable u
  grad : Measurable G
  state : MemLp u 2 (volume.restrict U)
  density : MemLp G 2 (volume.restrict U)
  parts : ∀ e : E, ‖e‖ = 1 → ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    -(∫ x in U, u x * fderiv ℝ φ x e) = ∫ x in U, ⟪G x,e⟫ * φ x

theorem ZeroTrace.extend (H : ZeroTrace U u G) (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) : WeakField (U.indicator u) (U.indicator G) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr H.state
  have hg := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr H.density
  refine ⟨H.meas.indicator hU,H.grad.indicator hU,
    IntegrableOn.integrable_indicator (H.state.integrable (by norm_num)) hU,
    IntegrableOn.integrable_indicator (H.density.integrable (by norm_num)) hU,
    hu.integrable_sq,hg.norm.integrable_sq,?_⟩
  intro e he φ hφ hk
  have h := H.parts e he φ hφ hk
  rw [← integral_indicator hU,← integral_indicator hU] at h
  refine Eq.trans (congrArg Neg.neg (integral_congr_ae ?_)) (h.trans (integral_congr_ae ?_))
  · exact .of_forall fun x => by by_cases h : x ∈ U <;> simp [h]
  exact .of_forall fun x => by by_cases h : x ∈ U <;> simp [h]

#print axioms ZeroTrace.extend

end NonLocalLib.Kernel.PhaseField

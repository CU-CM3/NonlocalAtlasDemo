module
public import NonLocalLib.Kernel.UpperDensity
public import NonLocalLib.Kernel.SegmentEnvelope
public import NonLocalLib.Kernel.ProbeReadings
public import NonLocalLib.Kernel.SectionField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local density bounds for the unbounded line data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

variable {s K R c : ℝ}
theorem density_large (hg : Integrable G volume) :
    ∀ᵐ z ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧ ∀ r, 0 < r → r ≤ s →
      (∫ y in closedBall z r, ‖G y‖) ≤ K * r^finrank ℝ (Screen e) := by
  let μ := (volume : Measure (Screen e)).withDensity (fun z => ‖G z‖ₑ)
  let : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hg.hasFiniteIntegral
  filter_upwards [upper_density μ] with z hz
  obtain ⟨K,hK,s,hs,h⟩ := hz
  refine ⟨K,hK,s,hs,fun r hr h' => ?_⟩
  have hh := h r hr h'
  unfold μ at hh
  rw [Measure.real,withDensity_apply _ measurableSet_closedBall] at hh
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable.restrict]
  exact hh

theorem reading_estimate {v : ℝ → ℝ} {M : ℝ} (hr : 0 < R)
    (ht : closedBall c R ⊆ Ioo a b) (hv : ∀ᵐ t ∂volume, t ∈ Icc a b → ‖v t‖ ≤ M) :
    |reading v c R| ≤ |M| * (R * hatMass) := by
  have hp := (probe_smooth c R).continuous.integrable_of_hasCompactSupport
    (μ:=volume) (probe_compact c hr)
  rw [← probe_mass c hr,← integral_const_mul,reading,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (hp.const_mul _) ?_)
  filter_upwards [hv] with t ht'
  rw [norm_mul,Real.norm_eq_abs (probe _ _ _),abs_of_nonneg (probe_bound _ _ _).1]
  by_cases hx : probe c R t = 0
  · simp [hx]
  have hh := ht (probe_support c hr (subset_tsupport _ (show t ∈ Function.support _ from hx)))
  exact mul_le_mul_of_nonneg_right ((ht' (Ioo_subset_Icc_self hh)).trans (le_abs_self _))
    (probe_bound _ _ _).1

#print axioms density_large
#print axioms reading_estimate

end NonLocalLib.Kernel.Slicing

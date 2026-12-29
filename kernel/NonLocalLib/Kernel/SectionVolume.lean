module
public import NonLocalLib.Kernel.LineEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measuring the part of an observation line inside a Borel set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem section_volume {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ]
    {e : ι → Body d} (he : Measurable e) (h : ∀ i, ‖e i‖ = 1) (hU : MeasurableSet U) :
    Measurable (fun p => volume (windowSet U e p)) ∧
    (∫⁻ p, volume (windowSet U e p) ∂lineMeasure μ e) = μ univ * volume U := by
  let F := (Prod.snd ⁻¹' U : Set (ι × Body d)).indicator (1 : ι × Body d → ℝ≥0∞)
  have hF : Measurable F := (show Measurable (1 : ι × Body d → ℝ≥0∞) from measurable_const).indicator (hU.preimage measurable_snd)
  have hc : (fun p => volume (windowSet U e p)) = lineSum e F := by
    funext p
    have hme : MeasurableSet (windowSet U e p) :=
      hU.preimage (show Continuous (point e p) by unfold point; fun_prop).measurable
    rw [← lintegral_indicator_one hme]
    apply lintegral_congr
    intro t
    by_cases ht : point e p t ∈ U
    · exact (Set.indicator_of_mem (show t ∈ windowSet U e p from ht) _).trans
        (Set.indicator_of_mem (show (p.1,point e p t) ∈ Prod.snd ⁻¹' U from ht) (1 : ι × Body d → ℝ≥0∞)).symm
    exact (Set.indicator_of_notMem (show t ∉ windowSet U e p from ht) _).trans
      (Set.indicator_of_notMem (show (p.1,point e p t) ∉ Prod.snd ⁻¹' U from ht) (1 : ι × Body d → ℝ≥0∞)).symm
  rw [hc]
  refine ⟨line_meas he hF,?_⟩
  rw [line_change he h hF]
  unfold F
  rw [lintegral_indicator_one (hU.preimage measurable_snd),← Measure.prod_prod]
  exact congrArg _ (by ext p; simp)

#print axioms section_volume

end NonLocalLib.Kernel.SliceLimit

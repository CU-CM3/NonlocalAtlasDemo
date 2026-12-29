module
public import NonLocalLib.Kernel.SliceJumps
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided limits of an indefinite integral including countably many atoms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

/-- Left-continuous primitive of a signed density. -/
def cumulative (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Iio x, f y ∂μ

theorem cumulative_limit (hf : Integrable f μ) {l : Filter ℝ} [l.IsCountablyGenerated]
    {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ y, ∀ᶠ x in l, y ∈ Iio x ↔ y ∈ s) :
    Tendsto (cumulative μ f) l (𝓝 (∫ y in s, f y ∂μ)) := by
  unfold cumulative
  simp_rw [← integral_indicator hs,← integral_indicator measurableSet_Iio]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall fun x => hf.1.indicator measurableSet_Iio)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _) hf.norm
  filter_upwards with y
  apply tendsto_const_nhds.congr'
  filter_upwards [h y] with x hx
  by_cases hy : y ∈ s <;> simp [indicator,hx,hy]

theorem cumulative_left (hf : Integrable f μ) (t : ℝ) :
    Tendsto (cumulative μ f) (𝓝[<] t) (𝓝 (cumulative μ f t)) := by
  refine cumulative_limit hf measurableSet_Iio ?_
  intro y
  by_cases hy : y < t
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy)] with x hx
    exact iff_of_true hx hy
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact iff_of_false (fun h => hy (lt_trans h hx)) hy

theorem cumulative_right (hf : Integrable f μ) (t : ℝ) :
    Tendsto (cumulative μ f) (𝓝[>] t) (𝓝 (cumulative μ f t + μ.real {t} * f t)) := by
  have hh : cumulative μ f t + μ.real {t} * f t = ∫ y in Iic t, f y ∂μ := by
    rw [cumulative,← smul_eq_mul,← integral_singleton,← setIntegral_union
      (disjoint_singleton_right.mpr (show t ∉ Iio t by simp)) (measurableSet_singleton t)
      hf.integrableOn hf.integrableOn,Iio_union_right]
  rw [hh]
  refine cumulative_limit hf measurableSet_Iic ?_
  intro y
  by_cases hy : y ≤ t
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact iff_of_true (lt_of_le_of_lt hy hx) hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hy))] with x hx
  exact iff_of_false (not_lt.mpr (le_of_lt hx)) hy

#print axioms cumulative_limit
#print axioms cumulative_left
#print axioms cumulative_right

end NonLocalLib.Kernel.Slicing

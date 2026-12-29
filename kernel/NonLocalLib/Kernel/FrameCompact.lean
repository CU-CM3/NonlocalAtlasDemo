module
public import NonLocalLib.Kernel.FrameAverage
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness of measured moving averages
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

theorem Frame.cauchy (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u) (x : E) (ht : ∀ n, 0 < t n) (hr : 0 < r)
    (hv : Tendsto t atTop (𝓝 r)) :
    CauchySeq (fun n => average μ A (t n) (u n) x) := by
  apply vector_cauchy
  intro y
  have hi := hw.ac_test hU hz hu hM hb x ht hr hv h.ac (h.read_integrable y)
  convert hi using 1
  funext n
  unfold average
  rw [← integral_inner (h.average_int (hu n) (hb n) x (ht n)) y]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [real_inner_smul_right,mul_comm]

omit [BorelSpace F] [FiniteDimensional ℝ F] in
theorem Frame.average_bound (h : Frame μ A) (hb : ∀ᵐ y, ‖w y‖ ≤ M)
    (x : E) (hr : 0 < r) :
    ‖average μ A r w x‖ ≤ M * μ.real univ := by
  unfold average
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [h.unit,h.moved hb x hr] with ξ hξ he
  exact (unit_project _ _ hξ).trans he

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem Frame.average_meas (h : Frame μ A) (hw : Measurable w) (r : ℝ) :
    Measurable (average μ A r w) := by
  have hx : Measurable (fun p : E × E => w (p.1 + r • p.2)) := hw.comp (by fun_prop)
  have hz : Measurable (fun p : E × E => A p.2) := h.measurable.comp measurable_snd
  have hy : Measurable (fun p : E × E => ⟪w (p.1+r • p.2),A p.2⟫) :=
    continuous_inner.measurable.comp (hx.prodMk hz)
  exact ((hy.smul hz).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

#print axioms Frame.cauchy
#print axioms Frame.average_bound
#print axioms Frame.average_meas

end NonLocalLib.Kernel.Observation

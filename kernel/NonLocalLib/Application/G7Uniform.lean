module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Attraction
public import NonLocalLib.Application.G7Sampling
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Counting windows and measuring conductances under the Haar law
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

abbrev law := (volume : Measure UnitAddCircle)
scoped instance prob : IsProbabilityMeasure law := ⟨UnitAddCircle.measure_univ⟩

def seen (h : ℝ) (x : UnitAddCircle) : UnitAddCircle → ℝ := (closedBall x (h/8)).indicator 1

variable {h : ℝ} {n : ℕ}

theorem seen_value (h : ℝ) (x y : UnitAddCircle) :
    seen h x y = if dist y x ≤ h/8 then 1 else 0 := by
  simp [seen,Set.indicator,mem_closedBall]

theorem seen_mass (hh : 0 < h) (ht : h ≤ 1) (x : UnitAddCircle) :
    ∫ y, seen h x y ∂law = h/4 := by
  rw [seen,integral_indicator_one isClosed_closedBall.measurableSet,
    Measure.real_def,law,AddCircle.volume_closedBall 1,min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem seen_num (z : Fin n → UnitAddCircle) (h : ℝ) (i : ℕ) :
    ∑ j, seen h (node h i) (z j) = (window z h i).card := by
  simp only [seen_value,window,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem link_cts (h : ℝ) (x : UnitAddCircle) : Continuous (link h x) := by
  exact smooth.continuous.comp ((continuous_const.dist continuous_id).div_const h)

theorem link_mass (hh : 0 < h) (ht : h ≤ 1) (x : UnitAddCircle) :
    h/4 ≤ ∫ y, link h x y ∂law := by
  have he : Integrable (link h x) law :=
    bounded (link_cts h x).measurable (B:=8) (fun y => by
      rw [abs_of_nonneg (link_bounds hh x y).1]; exact (link_bounds hh x y).2)
  rw [← seen_mass hh ht x]
  apply integral_mono_of_nonneg _ he
  · apply ae_of_all
    intro y
    rw [seen_value]
    split
    · exact strong hh (by rw [dist_comm]; linarith)
    exact (link_bounds hh _ _).1
  apply ae_of_all
  intro y
  rw [seen_value]
  split <;> norm_num

theorem translation (h : ℝ) (x : UnitAddCircle) :
    ∫ y, link h x y ∂law = ∫ y, link h 0 y ∂law := by
  rw [← integral_sub_right_eq_self (link h 0) x (μ:=law)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change link h x y = link h 0 (y-x)
  unfold link
  rw [dist_comm x,dist_comm 0,dist_zero_right,dist_eq_norm]

end NonLocalLib.Application.G7.Endpoint

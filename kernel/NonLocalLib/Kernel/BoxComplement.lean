module
public import NonLocalLib.Kernel.SecantTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of good columns forces small volume of an exceptional set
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

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

theorem box_estimate (he : ‖e‖ = 1) (hη : 0 < η) (hη' : η < 1)
    (hr : 0 < r) {Z : Set (Screen e)}
    (hh : (1-η)*volume.real (closedBall z r) ≤ volume.real (Z ∩ closedBall z r))
    (hA : MeasurableSet A) (hs : A ⊆ screenBox e z t r)
    (h : ∀ y ∈ Z ∩ closedBall z r,
      ENNReal.ofReal ((2-2*η)*r) ≤ volume (chord (screenBox e z t r \ A) e y)) :
    volume.real A ≤ 4*η*volume.real (ball (0:Screen e) 1)*r^finrank ℝ E := by
  let W := screenBox e z t r
  have hf : volume W ≠ ∞ := by
    unfold W
    rw [screenBox_size he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have ha := ENNReal.toReal_mono (ne_of_lt ((measure_mono sdiff_subset).trans_lt
    (lt_top_iff_ne_top.mpr hf))) (column_lower he h)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by nlinarith)] at ha
  have hv : volume.real W = 2*r * volume.real (closedBall z r) := by
    rw [Measure.real,screenBox_size he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hc : volume.real (W \ A) = volume.real W - volume.real A :=
    measureReal_sdiff hs hA hf
  have hb : (2-2*η)*r*((1-η)*volume.real (closedBall z r)) ≤ volume.real (W \ A) :=
    (mul_le_mul_of_nonneg_left hh (by nlinarith)).trans ha
  rw [hc,hv,Measure.addHaar_real_closedBall volume z hr.le] at hb
  rw [← dim_screen he,pow_add,pow_one]
  have hv' := unit_ball_positive (Screen e)
  linarith [show 0 ≤ η^2 * r * r^finrank ℝ (Screen e) * volume.real (ball (0:Screen e) 1)
    by positivity]

#print axioms box_estimate

end NonLocalLib.Kernel.Slicing

module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierAnnulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# G8 · positivity of the quadratic moment for a monotone cutoff
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

theorem nondegenerate (hη : Radial η B) (hη' : Voids.Profile η) (j : Fin d) :
    0 < moment η j := by
  let V := ball (0:Vec d) 2
  let F := fun z : Vec d => η ‖z‖*(z j)^2
  have hf : 0 ≤ F := fun z => mul_nonneg (hη.bound _ (norm_nonneg z)).1 (sq_nonneg _)
  have hm : Measurable F := (hη.meas.comp measurable_norm).mul (by fun_prop)
  have hi : IntegrableOn F V volume := by
    apply Integrable.mono' (g := fun _ => B*4)
      (integrableOn_const measure_ball_lt_top.ne) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:Vec d)) (ε := 2))]
      with z hz
    have hh : |z j| ≤ 2 := by
      rw [mem_ball,dist_zero_right] at hz
      exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le z j).trans hz.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (hf z)]
    have hs : (z j)^2 ≤ 4 := by nlinarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
    exact mul_le_mul (hη.bound _ (norm_nonneg z)).2 hs (sq_nonneg _) hη.pos.le
  let e : Vec d := EuclideanSpace.single j (1/2)
  have hn : ‖e‖ = (1/2:ℝ) := by norm_num [e,EuclideanSpace.single]
  have he : e j = (1/2:ℝ) := by simp [e,EuclideanSpace.single]
  have hs : ball e (1/4) ⊆ Function.support F ∩ V := by
    intro z hz
    rw [mem_ball] at hz
    have hz' : ‖z‖ ≤ 1 := by
      have h := dist_triangle z e 0
      rw [dist_zero_right,dist_zero_right,hn] at h
      linarith
    have hne : z j ≠ 0 := by
      intro h0
      have h := PiLp.norm_apply_le (z-e) j
      rw [dist_eq_norm] at hz
      norm_num [he,h0] at h
      linarith
    have hp := zero_lt_one.trans_le (hη'.near _ ⟨norm_nonneg z,hz'⟩)
    refine ⟨(mul_pos hp (sq_pos_of_ne_zero hne)).ne',mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    linarith
  rw [moment]
  apply mul_pos (by norm_num)
  apply (integral_pos_iff_support_of_nonneg hf hi).mpr
  have hS : MeasurableSet (Function.support F) := hm (measurableSet_singleton (0:ℝ)).compl
  rw [Measure.restrict_apply hS]
  exact (measure_ball_pos volume _ (by norm_num : 0 < (1/4:ℝ))).trans_le (measure_mono hs)

end NonLocalLib.Application.G8.PowerBarrier

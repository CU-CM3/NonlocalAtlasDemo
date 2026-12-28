module

public import NonLocalLib.Application.H3FifthOperational
public import NonLocalLib.Application.H3FifthRay

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Distribution of the inverse clock from one-time stable scaling
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open NonLocalLib.Kernel.InverseClock
open Orbit NonLocalLib.Kernel.RandomTime
variable {U : W → ℝ → ℝ}

structure ClockLaw (Q : Measure W) (U : W → ℝ → ℝ) (g : ℝ → ℝ) (β : ℝ) : Prop where
  paths : ∀ w, Path (U w)
  coordinates : ∀ r ≥ 0, Measurable (fun w => U w r)
  scaling : ∀ r > 0, Q.map (fun w => U w r) =
    Q.map (fun w => rootTime β r*U w 1)
  density : Q.map (fun w => U w 1) = ray.withDensity (fun x => ENNReal.ofReal (g x))

theorem clock_le (hb : 0 < β) (ht : 0 < t) (hr : 0 < r) (hx : 0 < x) :
    clock t β x ≤ r ↔ t ≤ rootTime β r*x := by
  have h₁ := Real.rpow_le_rpow_iff (div_pos ht hx).le (scale_pos β hr).le hb
  rw [scale_pow hb hr,div_le_iff₀ hx] at h₁
  exact h₁

omit [IsProbabilityMeasure Q] in
theorem ClockLaw.positive (c : ClockLaw Q U g β) (w : W) : 0 < U w 1 := by
  simpa only [(c.paths w).start] using
    (c.paths w).rising (show (0:ℝ) ∈ Ici 0 from le_rfl) one_pos.le one_pos

theorem ClockLaw.inverse_distribution (c : ClockLaw Q U g β) (hb : 0 < β) (ht : 0 < t) :
    Q.map (fun w => inverse (U w) t) = Q.map (fun w => clock t β (U w 1)) := by
  have hm := inverse_measurable c.paths c.coordinates t
  have hv : Measurable (clock t β) := by unfold clock; fun_prop
  have hd := c.coordinates 1 one_pos.le
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply (show Measurable (fun w => clock t β (U w 1)) from hv.comp hd) measurableSet_Iic]
  by_cases hr : 0 < r
  · have he := congrArg (fun m : Measure ℝ => m (Ici t)) (c.scaling r hr)
    have hf : Measurable (fun w => rootTime β r*U w 1) := measurable_const.mul hd
    rw [Measure.map_apply (c.coordinates r hr.le) measurableSet_Ici,
      Measure.map_apply hf measurableSet_Ici] at he
    convert he using 2
    · ext w
      exact (c.paths w).inverse_le_iff hr.le
    ext w
    exact clock_le hb ht hr (c.positive w)
  congr 1
  ext w
  exact iff_of_false ((le_of_not_gt hr).trans_lt ((c.paths w).inverse_pos ht)).not_ge
    ((le_of_not_gt hr).trans_lt (clock_pos ht (c.positive w) β)).not_ge

#print axioms ClockLaw.inverse_distribution

end Kinetic

end NonLocalLib.Application.H3Fifth

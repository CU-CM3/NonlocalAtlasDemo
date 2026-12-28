module

public import NonLocalLib.Application.H3FifthFrequencyDensity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The Fourier multiplier determined by a probability convolution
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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : ℝ → X → ℝ} {φ : X → ℂ}

omit [SFinite μ] in
theorem Densities.bound (d : Densities μ p) (hy : 0 < y) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ‖spectral μ φ (p y)‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm (x : X) : ‖(p y x : ℂ) * φ x‖ ≤ p y x := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (d.positive y hy x)]
    exact mul_le_of_le_one_right (d.positive y hy x) (hb x)
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (d.integrable _ hy) (Eventually.of_forall hm)).trans_eq (d.mass y hy)

omit [SFinite μ] in
theorem Mode.nonneg (m : Mode μ p φ z) (d : Densities μ p) : 0 ≤ z.re := by
  have hi := d.bound one_pos m.bounded
  rw [m.symbol _ one_pos,Complex.ofReal_one,mul_one,Complex.norm_exp,Complex.neg_re,
    exp_le_one_iff,neg_nonpos] at hi
  exact hi

variable [AddCommGroup X] {k : X →+ ℝ}

def wave (k : X →+ ℝ) (x : X) := Complex.exp (-Complex.I * k x)

omit [MeasurableSpace X] in
theorem wave_zero (k : X →+ ℝ) : wave k 0 = 1 := by
  simp [wave]

omit [MeasurableSpace X] in
theorem wave_add (k : X →+ ℝ) (x y : X) : wave k (x+y) = wave k x * wave k y := by
  rw [wave,wave,wave,map_add,Complex.ofReal_add,mul_add,Complex.exp_add]

omit [MeasurableSpace X] in
theorem wave_norm (k : X →+ ℝ) (x : X) : ‖wave k x‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re]

omit [SFinite μ] in
theorem wave_mode (hk : Measurable k)
    (hs : ∀ y > 0, spectral μ (wave k) (p y) = Complex.exp (-z*y)) :
    Mode μ p (wave k) z :=
  ⟨by unfold wave; fun_prop,fun x => (wave_norm k x).le,hs⟩

#print axioms Mode.nonneg

end Kinetic

end NonLocalLib.Application.H3Fifth

module

public import NonLocalLib.Application.E6ContinueMollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N4 · The zero-exterior completion in the global fractional norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {μ : Measure E} {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


/-- This measure includes the entire Gagliardo weight, with coefficient one. -/
def pairs (μ : Measure E) (s : ℝ) := jumps μ (2*s) 1

def size (μ : Measure E) (s : ℝ) (u : E → ℝ) :=
  (∫ x, u x ^ 2 ∂μ) + ∫ z, inc u z ^ 2 ∂pairs μ s

structure Sob (μ : Measure E) (s : ℝ) (u : E → ℝ) : Prop where
  meas : Measurable u
  base : MemLp u 2 μ
  diff : MemLp (inc u) 2 (pairs μ s)

structure Test (Ω : Set E) (u : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  inside : tsupport u ⊆ Ω

/-- Completion in the norm of H^s on the full space (p. 1368).
Use measurable representatives. The squared norm and the norm define the same
neighbourhoods of zero. -/
structure Solution (μ : Measure E) (s : ℝ) (Ω : Set E) (u : E → ℝ)
    : Prop extends Sob μ s u where
  outside : ∀ᵐ x ∂μ, x ∉ Ω → u x = 0
  approx : ∀ ε : ℝ, 0 < ε → ∃ v, Test Ω v ∧ Sob μ s v ∧ size μ s (u-v) < ε

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
theorem inc_sub (u v : E → ℝ) : inc (u-v) = inc u-inc v := by
  ext z
  simp only [inc,Pi.sub_apply]
  ring

theorem Sob.sub (hu : Sob μ s u) (hv : Sob μ s v) : Sob μ s (u-v) where
  meas := hu.meas.sub hv.meas
  base := hu.base.sub hv.base
  diff := by rw [inc_sub];exact hu.diff.sub hv.diff

theorem Sob.add (hu : Sob μ s u) (hv : Sob μ s v) : Sob μ s (u+v) where
  meas := hu.meas.add hv.meas
  base := hu.base.add hv.base
  diff := by
    have e : inc (u+v) = inc u+inc v := by ext z;simp only [inc,Pi.add_apply];ring
    rw [e]
    exact hu.diff.add hv.diff

theorem size_nonneg (μ : Measure E) (s : ℝ) (u : E → ℝ) : 0 ≤ size μ s u :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem sum_two {X : Type*} [MeasurableSpace X] {ν : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ x, (a x+b x)^2 ∂ν) ≤ 2*((∫ x, a x^2 ∂ν)+∫ x, b x^2 ∂ν) := by
  rw [← integral_add ha.integrable_sq hb.integrable_sq,← integral_const_mul]
  exact integral_mono (ha.add hb).integrable_sq
    ((ha.integrable_sq.add hb.integrable_sq).const_mul _) fun x => by
      nlinarith [sq_nonneg (a x-b x)]

theorem size_three (hu : Sob μ s u) (hv : Sob μ s v) (hf : Sob μ s f) :
    size μ s (u-f) ≤ 2*(size μ s (u-v)+size μ s (v-f)) := by
  have a := sum_two (hu.base.sub hv.base) (hv.base.sub hf.base)
  have b := sum_two (hu.diff.sub hv.diff) (hv.diff.sub hf.diff)
  unfold size
  simp only [inc_sub,Pi.sub_apply]
  simp only [Pi.sub_apply,sub_add_sub_cancel] at a b
  linarith only [a,b]

end NonLocalLib.Application.N4.Conforming

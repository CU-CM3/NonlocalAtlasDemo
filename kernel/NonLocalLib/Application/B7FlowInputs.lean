module

public import NonLocalLib.Application.B7FlowFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Kernel, symmetric and antisymmetric parts, and comparison hypotheses

Here C and D are square roots of the comparison constants. The second comparison
uses the zero quotient on the zero set. Compatibility controls that set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

def sym (p : E × E → ℝ≥0∞) (z : E × E) := (p z + p z.swap) / 2

def anti (p : E × E → ℝ≥0∞) (z : E × E) := ((p z).toReal - (p z.swap).toReal)/2

def data (Ω : Set E) (p r : E × E → ℝ≥0∞) :=
  scalar Ω (realPart (sym p)) (anti p) (realPart r)

structure Inputs (p r : E × E → ℝ≥0∞) (C D : ℝ) : Prop where
  kernel : Measurable p
  comparator : Measurable r
  symmetric : ∀ z, r (Prod.swap z) = r z
  compat : ∀ᵐ z ∂ν, r z = 0 → anti p z = 0
  localMoment : Moment (sym p)
  first : First (sym p) r C
  second : ∀ᵐ x ∂volume, (∫⁻ y, ENNReal.ofReal ((anti p (x,y))^2 / (r (x,y)).toReal)) ≤
    ENNReal.ofReal (D^2)
  c : 0 ≤ C
  d : 0 ≤ D

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
theorem sym_swap (p : E × E → ℝ≥0∞) (z : E × E) : sym p z.swap = sym p z := by
  simp only [sym,Prod.swap_swap,add_comm]

namespace Inputs
variable (H : Inputs p r C D)
include H

theorem measurable_sym : Measurable (sym p) := by
  have hk := H.kernel
  unfold sym; fun_prop

theorem measurable_anti : Measurable (anti p) := by
  have hk := H.kernel
  unfold anti; fun_prop

theorem real_sym : ∀ᵐ z ∂ν, z.1 ≠ z.2 →
    realPart (sym p) z = ((p z).toReal + (p z.swap).toReal)/2 := by
  filter_upwards [H.localMoment.off H.measurable_sym] with z hz
  intro h
  have hn : p z + p z.swap ≠ ⊤ := fun he => hz h
    (ENNReal.div_eq_top_iff.mpr (Or.inr ⟨he,by norm_num⟩))
  have hf := ENNReal.add_ne_top.mp hn
  rw [realPart,sym,ENNReal.toReal_div,ENNReal.toReal_add hf.1 hf.2]
  norm_num

theorem compat_real : ∀ᵐ z ∂ν, realPart r z = 0 → anti p z = 0 := by
  filter_upwards [H.compat,H.first.off H.measurable_sym (sym_swap p) H.localMoment H.comparator]
    with z hh he
  intro hz
  by_cases hd : z.1 = z.2
  · have h : z.swap = z := Prod.ext hd.symm hd
    simp [anti,h]
  apply hh
  rw [← ENNReal.ofReal_toReal (he hd)]
  change (r z).toReal = 0 at hz
  rw [hz,ENNReal.ofReal_zero]

end Inputs

end NonLocalLib.Application.B7.Flow

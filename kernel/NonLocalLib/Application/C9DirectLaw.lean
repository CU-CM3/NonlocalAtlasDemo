module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · A probability majorant for an increment kernel
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}


def weight (s : ℝ) (h z : X) := ‖delta s h (-z)‖ + g s z

def mass (s : ℝ) (h : X) := ∫ z, weight s h z

def law (s : ℝ) (h : X) :=
  (volume : Measure X).withDensity (fun z => ENNReal.ofReal (weight s h z / mass s h))

theorem weight_pos (hs : 0 < s) (h z : X) : 0 ≤ weight s h z :=
  add_nonneg (norm_nonneg _) (g_pos hs z)

theorem weight_meas (h : X) : Measurable (weight s h) := by
  refine Measurable.add ?_ (g_meas n s)
  unfold delta C10.recoveryKernel
  fun_prop

variable [NeZero n]

theorem weight_int (hs : 0 < s) (hl : s < 1) (h : X) : Integrable (weight s h) :=
  (shift hs hl h).1.norm.comp_neg.add (g_int n hs)

theorem mass_pos (hs : 0 < s) (hl : s < 1) (h : X) : 0 < mass s h := by
  refine lt_of_lt_of_le ?_ (integral_mono (g_int n hs) (weight_int hs hl h)
    (fun z => le_add_of_nonneg_left (norm_nonneg _)))
  rw [g_one n hs]; exact zero_lt_one

theorem prob (hs : 0 < s) (hl : s < 1) (h : X) : IsProbabilityMeasure (law s h) := by
  have hW := mass_pos hs hl h
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((weight_int hs hl h).div_const _)
      (ae_of_all _ fun z => div_nonneg (weight_pos hs h z) hW.le),integral_div,
    show (∫ z, weight s h z) = mass s h from rfl,div_self hW.ne',ENNReal.ofReal_one]

end NonLocalLib.Application.C9.Direct

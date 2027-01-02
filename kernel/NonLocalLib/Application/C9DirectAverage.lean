module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Increment majorant as a translated probability average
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


variable [NeZero n]

theorem average (hs : 0 < s) (hl : s < 1) (h x : X) (u : X → ℝ) :
    (∫ z, weight s h (x-z) * u z) = mass s h * mean (movePoint n) (law s h) u x := by
  have hW := mass_pos hs hl h
  unfold mean law
  rw [integral_withDensity_eq_integral_toReal_smul
    ((weight_meas h).div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul,← integral_sub_left_eq_self (μ:=volume)
      (fun z => weight s h (x-z) * u z) x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_sub_cancel,ENNReal.toReal_ofReal (div_nonneg (weight_pos hs h z) hW.le)]
  change _ = mass s h * (weight s h z / mass s h * u (x-z))
  field_simp

end NonLocalLib.Application.C9.Direct

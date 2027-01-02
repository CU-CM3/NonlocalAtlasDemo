module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# C9 · Translation estimate on compact tests before taking the norm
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


open C10.Derivative

def coefficient (s : ℝ) (h : X) := normalization n (-s) * mass s h

variable [NeZero n]

theorem coefficient_pos (hs : 0 < s) (hl : s < 1) (h : X) : 0 < coefficient s h :=
  mul_pos (normPos n (s:=-s) (by linarith) (by linarith)) (mass_pos hs hl h)

theorem pointwise (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h x : X) :
    ‖f (x+h) - f x‖ ≤ coefficient s h *
      mean (movePoint n) (law s h) (fun z => ‖grad s f z‖) x := by
  obtain ⟨_,_,hm,_,M,hM⟩ := smoothGradient hs hl hd hc
  have hp := normPos n (s:=-s) (by linarith) (by linarith)
  rw [coefficient,mul_assoc,← average hs hl,fundamentalTheorem hs hl hd hc,
    norm_mul,Real.norm_of_nonneg hp.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) hp.le
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ ?_
  · exact ((weight_int hs hl h).comp_sub_left x).mul_bdd hm.norm.aestronglyMeasurable
      (ae_of_all _ fun z => (norm_norm _).trans_le (hM z))
  · filter_upwards with z
    unfold weight delta
    rw [neg_sub,show z-x-h = z-(x+h) by abel]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (g_pos hs _)) (norm_nonneg _))

end NonLocalLib.Application.C9.Direct

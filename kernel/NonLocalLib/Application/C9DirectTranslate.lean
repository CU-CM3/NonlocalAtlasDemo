module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Translation in the scalar Lp space and control by the mean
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

variable [Fact (1 ≤ ENNReal.ofReal p)]


def translate (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (h : X) : LpR n p →ₗᵢ[ℝ] LpR n p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)

theorem translate_ae (h : X) (u : LpR n p) :
    ∀ᵐ x, translate p h u x = u (x+h) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

theorem by_mean {ν : Measure X} [IsProbabilityMeasure ν] {A : ℝ} (ha : 0 ≤ A)
    {d : X → X} {u : LpR n p} {v : LpV n p} (hv : (v : X → X) =ᵐ[volume] d)
    (h : ∀ᵐ x, ‖u x‖ ≤ A * mean (movePoint n) ν (fun z => ‖d z‖) x) :
    ‖u‖ ≤ A * ‖v‖ := by
  have hd := memLp_congr_ae hv |>.mp (Lp.memLp v)
  obtain ⟨hm,hb⟩ := mean_est ν Fact.out ENNReal.ofReal_ne_top hd.norm
  let m := hm.toLp _
  have he : ‖m‖ ≤ ‖v‖ := by
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hm.coeFn_toLp,eLpNorm_congr_ae hv]
    rw [eLpNorm_norm _ hd.aestronglyMeasurable] at hb
    exact ENNReal.toReal_mono hd.eLpNorm_lt_top.ne hb
  refine le_trans (b := ‖A • m‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [h,Lp.coeFn_smul A m,hm.coeFn_toLp] with x hx he' hm'
    rw [he',Pi.smul_apply,show m x = _ from hm',smul_eq_mul]
    exact hx.trans (Real.le_norm_self _)
  · rw [norm_smul,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left he ha

end NonLocalLib.Application.C9.Direct

module

public import NonLocalLib.Application.C13CompactLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm convergence of differences and lower finite exponents
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ B R : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω S : Set (Space n)} {F : ℕ → Space n → ℝ}

/-- Lᵠ convergence in the affine class with fixed exterior values.
The convergence norm is applied to the differences. -/
def Vanishes (q : ℝ≥0∞) (F : ℕ → X → ℝ) :=
  (∀ i, MemLp (F i) q volume) ∧ Tendsto (fun i => eLpNorm (F i) q volume) atTop (𝓝 0)

theorem of_size (hm : ∀ i, InP p (F i))
    (ht : Tendsto (fun i => size p (F i)) atTop (𝓝 0)) :
    Vanishes (ENNReal.ofReal p) F := by
  refine ⟨hm,?_⟩
  have t := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at t
  exact t.congr' (Eventually.of_forall fun i => ENNReal.ofReal_toReal (hm i).eLpNorm_ne_top)

theorem below (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hq : 0 < q) (hle : q ≤ p)
    (hs : ∀ i, S.indicator (F i) =ᵐ[volume] F i)
    (hm : ∀ i, InP p (F i)) (ht : Tendsto (fun i => size p (F i)) atTop (𝓝 0)) :
    Vanishes (ENNReal.ofReal q) F := by
  let D := volume S ^ (1 / q - 1 / p)
  have hd : D ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq hle)) hfin).ne
  have b (i) : eLpNorm (F i) (ENNReal.ofReal q) volume ≤
      eLpNorm (F i) (ENNReal.ofReal p) volume * D := by
    rw [← eLpNorm_congr_ae (hs i),← eLpNorm_congr_ae (p:=ENNReal.ofReal p) (hs i),
      eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
    simpa only [Measure.restrict_apply_univ,ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (hq.trans_le hle).le,D] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hle)
        (hm i).aestronglyMeasurable.restrict (μ:=volume.restrict S)
  refine ⟨fun i => (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hq).ne').mpr
    ((b i).trans_lt (ENNReal.mul_lt_top (hm i).eLpNorm_lt_top hd.lt_top)),?_⟩
  have h := ENNReal.Tendsto.mul_const (of_size hm ht).2 (Or.inr hd)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) b

end NonLocalLib.Application.C13.Compact

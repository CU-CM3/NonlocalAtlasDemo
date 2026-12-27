module

public import NonLocalLib.Application.E1Interior
public import NonLocalLib.Application.E4Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A single source bound for all allowed integrability exponents

The reciprocal of ∞ is zero. The estimate includes q = 1 with exponent zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w f v : X → ℝ}
variable {S T : Set X}

def reciprocal (Q : ℝ≥0∞) := 1 / Q.toReal

variable {Q : ℝ≥0∞}

theorem reciprocal_pos (Q : ℝ≥0∞) : 0 ≤ reciprocal Q := by unfold reciprocal; positivity

theorem reciprocal_le (hq : 1 ≤ Q) : reciprocal Q ≤ 1 := by
  by_cases he : Q = ⊤
  · simp [he,reciprocal]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simpa using ENNReal.toReal_mono he hq) |>.trans (by norm_num)

structure Source (ν : Measure X) (b F : ℝ) (f : X → ℝ) : Prop where
  nonneg : 0 ≤ F
  finite : Integrable f ν
  estimate : ∀ S : Set X, (∫ x in S, |f x| ∂ν) ≤ F * ν.real S ^ (1-b)

theorem source_of_lp [IsFiniteMeasure ν] (hq : 1 ≤ Q) (hf : MemLp f Q ν) :
    Source ν (reciprocal Q) (eLpNorm f Q ν).toReal f := by
  refine ⟨ENNReal.toReal_nonneg,hf.integrable hq,?_⟩
  intro S
  have hh := hf.aestronglyMeasurable.restrict (s := S)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hh
  rw [ENNReal.toReal_one,div_one,Measure.restrict_apply_univ] at he
  have hm := eLpNorm_mono_measure (p := Q) f (Measure.restrict_le_self (s := S) (μ := ν))
  have hn : ν S ^ (1-reciprocal Q) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (reciprocal_le hq)) (measure_ne_top _ _)).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hn)
    (he.trans (mul_le_mul_of_nonneg_right hm bot_le))
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, eLpNorm_one_eq_lintegral_eNorm hh,
    ← integral_norm_eq_lintegral_eNorm hh] at h
  simpa only [Real.norm_eq_abs,Measure.real] using h

theorem Source.neg (hf : Source ν b F f) : Source ν b F (fun x => -f x) :=
  ⟨hf.nonneg,hf.finite.neg,fun S => by simpa using hf.estimate S⟩

end NonLocalLib.Application.E4.Bound

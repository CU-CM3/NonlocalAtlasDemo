module

public import NonLocalLib.Application.E4BoundSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating the source against a truncated test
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

def upper (v : X → ℝ) (t : ℝ) := {x | t < v x}

def count (ν : Measure X) (v : X → ℝ) (t : ℝ) := ν.real (upper v t)

theorem upper_meas (hv : Measurable v) (t : ℝ) : MeasurableSet (upper v t) :=
  measurableSet_lt measurable_const hv

theorem count_nn (ν : Measure X) (v : X → ℝ) (t : ℝ) : 0 ≤ count ν v t :=
  ENNReal.toReal_nonneg

theorem Source.restrict (hf : Source ν b F f) (hS : MeasurableSet S) :
    Source (ν.restrict S) b F f := by
  refine ⟨hf.nonneg,hf.finite.restrict,?_⟩
  intro T
  rw [Measure.restrict_restrict' hS, Measure.real, Measure.restrict_apply' hS]
  exact hf.estimate _

def cap (f w : X → ℝ) (t : ℝ) (x : X) := |f x| * min (w x) t

theorem cap_int (hf : Integrable f ν) (hw : Measurable w)
    (hn : ∀ x, 0 ≤ w x) (ht : 0 ≤ t) : Integrable (cap f w t) ν := by
  have hm : AEStronglyMeasurable (cap f w t) ν := hf.abs.aestronglyMeasurable.mul
    (hw.min measurable_const).aestronglyMeasurable
  apply (hf.abs.mul_const t).mono' hm
  filter_upwards with x
  unfold cap
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (le_min (hn x) ht))]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)

theorem Source.layer (hf : Source ν b F f) (hv : Measurable v)
    (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ v x)
    (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (∫ x, cap f w (t+d) x ∂ν) ≤
      (∫ x, cap f w t x ∂ν) + (F*count ν v t^(1-b))*d := by
  let S := upper v t
  have hs : MeasurableSet S := upper_meas hv t
  have hi := (hf.finite.abs.mul_const d).indicator hs
  have h := cap_int hf.finite hw hn ht
  have h₁ : (∫ x, cap f w (t+d) x ∂ν) ≤
      ∫ x, (cap f w t x + S.indicator (fun y => |f y| * d) x) ∂ν := by
    apply integral_mono (cap_int hf.finite hw hn (add_nonneg ht hd)) (h.add hi)
    intro x
    rw [Pi.add_apply]
    unfold cap
    by_cases hx : t < v x
    · rw [indicator_of_mem (show x ∈ S from hx),← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rcases le_total (w x) t with h₀|h₀
      · rw [min_eq_left h₀]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hd)
      rw [min_eq_right h₀]
      exact min_le_right _ _
    have h₀ := (hle x).trans (not_lt.mp hx)
    rw [indicator_of_notMem (show x ∉ S from hx),add_zero,min_eq_left h₀,
      min_eq_left (h₀.trans (le_add_of_nonneg_right hd))]
  rw [integral_add h hi, integral_indicator hs,integral_mul_const] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hf.estimate _) hd))

end NonLocalLib.Application.E4.Bound

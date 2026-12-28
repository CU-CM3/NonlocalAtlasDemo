module

public import NonLocalLib.Application.G8VoidsResults
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Exponential moments of the actual sample count in a measurable region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

def hits (z : ℕ → E) (n : ℕ) (S : Set E) :=
  ∑ i ∈ Finset.range n, S.indicator (fun _ => (1:ℝ)) (z i)

omit [MeasurableSpace E] in
theorem hits_bounds (z : ℕ → E) (n : ℕ) (S : Set E) :
    hits z n S ∈ Icc 0 (n:ℝ) := by
  have h (i : ℕ) : S.indicator (fun _ => (1:ℝ)) (z i) ∈ Icc 0 1 := by
    by_cases hi : z i ∈ S <;> simp [hi]
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1, ?_⟩
  apply (Finset.sum_le_sum (s := Finset.range n) fun i _ => (h i).2).trans
  simp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem measurable_hits (h : Sample P μ Z) (n : ℕ) (hs : MeasurableSet S) :
    Measurable fun ω => hits (fun i => Z i ω) n S :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hs).comp (h.laws i).measurable

omit [MeasurableSpace E] [IsProbabilityMeasure μ] in
theorem bernoulli {B : Set X} (hb : MeasurableSet B) (t : ℝ) :
    mgf (B.indicator (fun _ => (1:ℝ))) P t =
      1 + P.real B * (exp t - 1) := by
  have he : (fun x => exp (t * B.indicator (fun _ => (1:ℝ)) x)) =
      fun x => 1 + B.indicator (fun _ => exp t - 1) x := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [mgf,he,integral_add (integrable_const _) ((integrable_const _).indicator hb),
    integral_indicator hb,setIntegral_const,smul_eq_mul]
  simp

omit [IsProbabilityMeasure μ] in
theorem hits_mgf (h : Sample P μ Z) (n : ℕ) (hs : MeasurableSet S) (t : ℝ) :
    (∫ ω, exp (t * hits (fun i => Z i ω) n S) ∂P) =
      (1 + μ.real S * (exp t - 1))^n := by
  let F := S.indicator (fun _ => (1:ℝ))
  have hm : Measurable F := measurable_const.indicator hs
  have hi := h.independent.comp (fun _ => F) (fun _ => hm)
  have he (i : ℕ) : mgf (F ∘ Z i) P t = 1 + μ.real S * (exp t - 1) := by
    have hh := bernoulli (P := P) ((h.laws i).measurable hs) t
    rw [Measure.real_def,(h.laws i).measure_preimage hs.nullMeasurableSet] at hh
    have hF : F ∘ Z i = (Z i ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
      ext x
      by_cases hx : Z i x ∈ S <;> simp [F,hx]
    rw [hF,hh,Measure.real_def]
  have hh := hi.mgf_sum (t := t) (fun i => hm.comp (h.laws i).measurable) (Finset.range n)
  simp_rw [he] at hh
  simpa only [mgf,Finset.sum_apply,Function.comp_apply,Finset.prod_const,
    Finset.card_range,hits,F] using hh

end NonLocalLib.Application.G8.Barrier

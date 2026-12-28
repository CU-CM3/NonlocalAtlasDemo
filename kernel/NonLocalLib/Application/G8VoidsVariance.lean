module

public import NonLocalLib.Application.G8VoidsOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability that all but a null set lies near the sample
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {F : X → E → ℝ} {A : ℝ}

theorem variance_bound {H : X → ℝ} (hm : Measurable H) (hb : ∀ x, H x ∈ Icc 0 1)
    (h : (∫ x, (H x)^2 ∂P) ≤ (∫ x, H x ∂P)^2 + A) :
    P.real {x | H x = 0} * (∫ x, H x ∂P)^2 ≤ A := by
  let m := ∫ x, H x ∂P
  let S := {x | H x = 0}
  have hs : MeasurableSet S := measurableSet_eq_fun hm measurable_const
  have hi : Integrable (fun x => (H x)^2) P := by
    simp only [sq]
    exact bounded_int (hm.mul hm) (fun x => prod_unit (hb x) (hb x))
  have hj := (bounded_int (P := P) hm hb).const_mul (2*m)
  have hk := integrable_const (μ := P) (m^2)
  have he : (∫ x, S.indicator (fun _ => m^2) x ∂P) ≤
      ∫ x, (H x)^2 - 2*m*H x + m^2 ∂P := by
    apply integral_mono (hk.indicator hs) ((hi.sub hj).add hk)
    intro x
    change S.indicator (fun _ => m^2) x ≤ (H x)^2 - 2*m*H x + m^2
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,show H x = 0 from hx]
      simp
    rw [indicator_of_notMem hx]
    nlinarith only [sq_nonneg (H x-m)]
  have hi₁ : Integrable (fun x => H x ^ 2 - 2*m*H x) P := hi.sub hj
  rw [integral_indicator_const _ hs,smul_eq_mul,integral_add hi₁ hk,
    integral_sub hi hj,integral_const_mul,integral_const,probReal_univ,one_smul] at he
  change P.real S * m^2 ≤ A
  change (∫ x, (H x)^2 ∂P) ≤ m^2 + A at h
  change P.real S * m^2 ≤ (∫ x, (H x)^2 ∂P) - 2*m*m + m^2 at he
  linarith only [he,h]

theorem UnitKernel.zeros (h : UnitKernel F) {m : ℝ} (hm : 0 < m)
    (hl : ∀ x, m ≤ flipMean P F x)
    (hsep : ∀ x, ∃ B : Set E, MeasurableSet B ∧ μ.real B ≤ A ∧
      ∀ y ∉ B, joint P F x y ≤ flipMean P F x * flipMean P F y) :
    P.real {ω | average μ F ω = 0} ≤ A / m^2 := by
  have he : m ≤ ∫ ω, average μ F ω ∂P := by
    rw [h.swap P μ]
    have hv := integral_mono (integrable_const (μ := μ) m)
      (bounded_int (h.other P) (h.point P)) hl
    simpa only [integral_const,probReal_univ,one_smul] using hv
  rw [le_div_iff₀ (sq_pos_of_pos hm)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le he 2)
    measureReal_nonneg).trans
  exact variance_bound (h.mean μ) (fun ω => bounded_avg (h.bounds ω)) (h.control hsep)

end NonLocalLib.Application.G8.Voids

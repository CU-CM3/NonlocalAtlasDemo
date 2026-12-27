module

public import NonLocalLib.Application.F1EndpointExhaust
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominate the positive deviation by a finite sum of indicator functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}
variable {u : ℕ → ℝ}
open Finset

omit [MeasurableSpace X] in
theorem above_nn (q a : ℝ) (f : X → ℝ) (x : X) : 0 ≤ above q a f x :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem Levels.integral (h : Levels μ f u) (hf : Measurable f) (hq : 0 < q) (n : ℕ) :
    IntegrableOn (above q (u 0) f) {x | f x ≤ u n} μ ∧
    (∫ x in {x | f x ≤ u n}, above q (u 0) f x ∂μ) ≤
      ∑ k ∈ range n, mass k * (u (k+1)-u 0)^q := by
  have hm : MeasurableSet {x | f x ≤ u n} := measurableSet_le hf measurable_const
  have hi (k : ℕ) : MeasurableSet {x | u k < f x} := measurableSet_lt measurable_const hf
  have j (i) (_ : i ∈ range n) : Integrable (roof q f u i) μ :=
    (integrable_const _).indicator (hi i)
  have g := integrable_finsetSum _ j
  have le (x : X) : {x | f x ≤ u n}.indicator (above q (u 0) f) x ≤
      ∑ i ∈ range n, roof q f u i x := by
    by_cases e : f x ≤ u n
    · rw [indicator_of_mem (show x ∈ {x | f x ≤ u n} from e)]
      exact roof_bound h.mono hq x n e
    rw [indicator_of_notMem (show x ∉ {x | f x ≤ u n} from e)]
    exact sum_nonneg fun i _ => roof_nn h.mono q f x i
  have hj := g.mono_nonneg
    (f := {x | f x ≤ u n}.indicator (above q (u 0) f))
    ((show Measurable (above q (u 0) f) by unfold above;fun_prop).indicator hm).aestronglyMeasurable
    (Eventually.of_forall (indicator_nonneg (fun _ _ => above_nn _ _ _ _))) (Eventually.of_forall le)
  refine ⟨(integrable_indicator_iff hm).mp hj,?_⟩
  rw [← integral_indicator hm]
  refine (integral_mono hj g le).trans ?_
  rw [integral_finsetSum _ j]
  refine sum_le_sum (fun i _ => ?_)
  rw [roof,integral_indicator (hi i),setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((h.upper i).trans (half_le_self (mass_pos _).le))
    (Real.rpow_nonneg (sub_nonneg.mpr (h.mono (Nat.zero_le _))) _)

end NonLocalLib.Application.F1.Endpoint

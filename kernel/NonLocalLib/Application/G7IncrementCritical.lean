module

public import NonLocalLib.Application.H8CompleteSpace
public import NonLocalLib.Application.G7IncrementMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic test oscillation along incident geodesics at a stationary center
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Increment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {P : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {Φ : ℝ → ℝ} {f : E → ℝ} {p h A B C : ℝ}
    {x y : E} {n d : ℕ}

/-- Chord data for (71) at a critical point. In a Euclidean chart
the path is t ↦ x + t (y − x); no choice of a global lift is used. -/
structure Stationary (f : E → ℝ) (x : E) (r C : ℝ) : Prop where
  nonneg : 0 ≤ C
  path : ∀ y ∈ ball x r, ∃ a b c : ℝ → ℝ, a 0 = f x ∧ a 1 = f y ∧ b 0 = 0 ∧
    (∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt a (b t) t) ∧
    (∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt b (c t) t) ∧
    (∀ t ∈ Ioo (-1:ℝ) 1, |c t| ≤ C * (dist y x)^2)

theorem once {u v : ℝ → ℝ} (hc : 0 ≤ C)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Ioo (-1:ℝ) 1, |v t| ≤ C) :
    ∀ t ∈ Icc (-1:ℝ) 1, |u t-u 0| ≤ C := by
  have ht : ContinuousOn u (Icc (-1:ℝ) 1) :=
    fun t h => (hu t h).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt u (v t) t :=
    fun t h => hu t ⟨h.1.le,h.2.le⟩
  simpa using H8Complete.integrate_remainder (x := 0) (h := 1)
    zero_lt_one hc (by simpa using ht) (v := v) (by simpa using hd)
    (fun _ => u 0) (fun _ => 0) (fun t => hasDerivAt_const t _) rfl (by simpa using hv)

omit [MeasurableSpace E] [BorelSpace E] in
theorem oscillation (hs : Stationary f x h C) :
    ∀ y ∈ ball x h, |f x-f y| ≤ C * (dist y x)^2 := by
  intro y hy
  obtain ⟨a,b,c,ha,hb,hc,h₁,h₂,h₃⟩ := hs.path y hy
  have hp := mul_nonneg hs.nonneg (sq_nonneg (dist y x))
  have he := once hp h₂ h₃
  simp_rw [hc,sub_zero] at he
  have ht := once hp h₁ (fun t ht => he t ⟨ht.1.le,ht.2.le⟩) 1 (by norm_num)
  rwa [abs_sub_comm,ha,hb] at ht

end NonLocalLib.Application.G7.Increment

module

public import NonLocalLib.Application.G8VoidsHoles
public import NonLocalLib.Application.G8VoidsVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-sample coverage bound from a local mass estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [MetricSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {r R A : ℝ} {n : ℕ} {x y : E}

variable {d : ℕ} {K : ℝ}

def Growth (μ : Measure E) (d : ℕ) (K : ℝ) :=
  ∀ x : E, ∀ r > 0, μ.real (ball x r) ≤ K * r^d

def uncovered (μ : Measure E) (Z : ℕ → X → E) (n : ℕ) (r : ℝ) :=
  average μ (emptyBall Z n r)

theorem chance {p u : ℝ} (hp : p ≤ u) (hu : u ≤ 1/2) (h : 0 ≤ u) (n : ℕ) :
    exp ((n:ℝ) * -(2*u)) ≤ (1-p)^n := by
  rw [exp_natCast_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (2*u)) (show 0 ≤ 1-p by linarith)
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*u+1 by linarith),
    mul_nonneg h (sub_nonneg.mpr hu)]

theorem Sample.coverage (h : Sample P μ Z) (hg : Growth μ d K)
    (hr : 0 < r) (ht : K * r^d ≤ 1/2) (n : ℕ) :
    P.real {ω | uncovered μ Z n r ω = 0} ≤
      K * (2*r)^d / exp ((n:ℝ) * -(2*(K*r^d)))^2 := by
  apply (h.balls n r).zeros (exp_pos _)
  · intro x
    rw [h.fixed]
    exact chance (hg x r hr) ht (measureReal_nonneg.trans (hg x r hr)) _
  exact fun x => ⟨ball x (2*r),measurableSet_ball,hg x _ (by positivity),h.disjoint n r x⟩

end NonLocalLib.Application.G8.Voids

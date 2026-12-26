module

public import NonLocalLib.Application.G8MinimumTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth transition on a fixed annulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

structure Profile (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → ℝ
  K : ℝ
  nonneg : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  values : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  bound : ∀ x, ‖fderiv ℝ f x‖ ≤ K
  plateau : ∀ x, ‖x‖ ≤ 1/2 → f x = 1
  away : ∀ x, 3/4 ≤ ‖x‖ → f x = 0

theorem has_profile (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Nonempty (Profile E) := by
  let q : ContDiffBump (0 : E) := ⟨1/2,3/4,by norm_num,by norm_num⟩
  have h : ContDiff ℝ ∞ (q : E → ℝ) := q.contDiff
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) q.rOut).exists_bound_of_continuousOn
    (h.continuous_fderiv (by simp)).continuousOn
  refine ⟨q,|C|,abs_nonneg _,h,fun _ => ⟨q.nonneg,q.le_one⟩,?_,?_,?_⟩
  · intro x
    by_cases he : fderiv ℝ (q : E → ℝ) x = 0
    · simpa only [he,norm_zero] using abs_nonneg C
    exact (hC x (mem_closedBall.mpr (Scale.annulus q he).2)).trans (le_abs_self C)
  · intro x hx
    apply q.one_of_mem_closedBall
    rwa [mem_closedBall,dist_zero_right]
  intro x hx
  apply q.zero_of_le_dist
  rwa [dist_zero_right]

end NonLocalLib.Application.G8.Balls.Variational

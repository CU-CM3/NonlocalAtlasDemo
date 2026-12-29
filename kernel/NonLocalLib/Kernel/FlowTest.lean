module
public import NonLocalLib.Kernel.AlongSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional actions of a locally bounded distribution on smoothed profiles
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

def flow (f : E → ℝ) (x p : E) (s K : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ s → ∀ g : E → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ closedBall x t →
    ∀ M : ℝ, 0 ≤ M → (∀ z, |g z| ≤ M) →
      |∫ z, f z * fderiv ℝ g z (-p)| ≤ K * t^finrank ℝ E * M

theorem flow_deriv (h : flow f x p s K) (hi : Integrable f volume)
    (hr : 0 < r) (hs : 3*r ≤ s) (hy : y ∈ closedBall x (2*r)) :
    |fderiv ℝ (smoothScreen f hr) y p| ≤ rate E K := by
  rw [(smooth_has_deriv hi hr y).2]
  have hv := unit_ball_positive E
  obtain ⟨hc,ht⟩ := translated_test hr y
  have hs' : tsupport (translated y hr) ⊆ closedBall x (3*r) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by
      linarith [mem_closedBall.mp (ht hz),mem_closedBall.mp hy]))
  have hl := h (3*r) (by positivity) hs _ hc hs'
    (2^finrank ℝ E / (r^finrank ℝ E * volume.real (ball (0:E) 1))) (by positivity)
    (fun z => by
      rw [translated,abs_of_nonneg (pulse_bounds hr _).1]
      exact (pulse_bounds hr _).2)
  refine hl.trans_eq ?_
  rw [rate,mul_pow,show (6:ℝ) = 3*2 by norm_num,mul_pow]
  field_simp

#print axioms flow_deriv

end NonLocalLib.Kernel.Slicing

module
public import NonLocalLib.Kernel.PulseDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local derivative control at points of bounded upper density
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

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

def screening (f : E → ℝ) (x : E) (s K : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ s → ∀ g : E → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ closedBall x t →
  ∀ M : ℝ, 0 ≤ M → (∀ z, |g z| ≤ M) → ∀ p : E,
    |∫ z, f z * fderiv ℝ g z p| ≤ K * t^finrank ℝ E * M * ‖p‖

def rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ℝ) :=
  K * (6:ℝ)^finrank ℝ E / volume.real (ball (0:E) 1)

theorem rate_nonneg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hk : 0 ≤ K) :
    0 ≤ rate E K := by unfold rate; positivity

theorem screening.deriv (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hy : y ∈ closedBall x (2*r)) :
    ‖fderiv ℝ (smoothScreen f hr) y‖ ≤ rate E K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (rate_nonneg E hK)
  intro p
  rw [(smooth_has_deriv hi hr y).2,Real.norm_eq_abs]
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
      exact (pulse_bounds hr _).2) (-p)
  refine hl.trans_eq ?_
  rw [norm_neg,rate,mul_pow,show (6:ℝ) = 3*2 by norm_num,mul_pow]
  field_simp

theorem screening.oscillation (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hy : y ∈ closedBall x (2*r)) :
    |smoothScreen f hr y - smoothScreen f hr x| ≤ rate E K * dist y x := by
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact (convex_closedBall x (2*r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (smooth_has_deriv hi hr z).1.hasFDerivAt.hasFDerivWithinAt)
    (fun _ hz => h.deriv hi hK hr hs hz) (mem_closedBall_self (by positivity)) hy

#print axioms rate_nonneg
#print axioms screening.deriv
#print axioms screening.oscillation

end NonLocalLib.Kernel.Slicing

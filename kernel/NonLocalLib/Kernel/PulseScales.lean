module
public import NonLocalLib.Kernel.PulseOscillation
public import NonLocalLib.Kernel.PulseExchange
public import NonLocalLib.Kernel.PulseVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of regularizations between adjacent scales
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

theorem screening.twice (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (ht : 0 < t) (hs : 3*r ≤ s) (hlt : t ≤ 2*r) :
    |smoothScreen (smoothScreen f hr) ht x - smoothScreen f hr x| ≤ rate E K * t := by
  have hc : Continuous (smoothScreen f hr) :=
    continuous_iff_continuousAt.mpr (fun z => (smooth_has_deriv hi hr z).1.continuousAt)
  exact screen_mean ht hc _ fun y hy =>
    (h.oscillation hi hK hr hs (closedBall_subset_closedBall hlt hy)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (rate_nonneg E hK))

theorem screening.half (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) :
    |smoothScreen f (half_pos hr) x - smoothScreen f hr x| ≤ 2 * rate E K * r := by
  have h1 := h.twice hi hK hr (half_pos hr) hs (by linarith)
  have h2 := h.twice hi hK (half_pos hr) hr (by linarith) (by linarith)
  rw [pulse_exchange hi] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [mul_nonneg (rate_nonneg E hK) hr.le]

theorem screening.step (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (n : ℕ) :
    |smoothScreen f (show 0 < r*(1/2:ℝ)^n by positivity) x - smoothScreen f hr x| ≤
      4 * rate E K * (r - r*(1/2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < r*(1/2:ℝ)^n := by positivity
    have hl : 3*(r*(1/2:ℝ)^n) ≤ s := by
      nlinarith [show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)]
    have he : r*(1/2:ℝ)^(n+1) = r*(1/2:ℝ)^n /2 := by rw [pow_succ]; ring
    have hv := h.half hi hK hp hl
    simp only [he]
    rw [abs_le] at hv ih ⊢
    constructor <;> linarith

#print axioms screening.twice
#print axioms screening.half
#print axioms screening.step

end NonLocalLib.Kernel.Slicing

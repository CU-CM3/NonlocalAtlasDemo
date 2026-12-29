module
public import NonLocalLib.Kernel.AffineError
public import NonLocalLib.Kernel.CenteredPulse
public import NonLocalLib.Kernel.PulsePoint
public import NonLocalLib.Kernel.PulseScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic smoothing with an arbitrary affine part at each radius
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

def scaleFit (f : E → ℝ) (x : E) (s R K : ℝ) : Prop :=
  ∀ r, ∀ hr : 0 < r, 3*r ≤ s → r ≤ R →
    flatApprox (smoothScreen f hr) x r K ∧
    ∀ y ∈ closedBall x (2*r), |smoothScreen f hr y| ≤ K*R

theorem scaleFit.twice (h : scaleFit f x s R K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (ht : 0 < t) (hs : 3*r ≤ s) (hR : r ≤ R) (hlt : t ≤ 2*r) :
    |smoothScreen (smoothScreen f hr) ht x - smoothScreen f hr x| ≤ K * t := by
  have hc : Continuous (smoothScreen f hr) :=
    continuous_iff_continuousAt.mpr (fun z => (smooth_has_deriv hi hr z).1.continuousAt)
  obtain ⟨A,hA⟩ := (h r hr hs hR).1
  have hb := screen_mean ht (hc.sub (A.continuous.comp (continuous_id.sub continuous_const)))
    x (M:=K*t) (by
      intro y hy
      change |(smoothScreen f hr y - A (y - x)) - (smoothScreen f hr x - A (x-x))| ≤ _
      rw [sub_self,map_zero,sub_zero,sub_right_comm]
      exact (hA y (closedBall_subset_closedBall hlt hy)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hK))
  change |smoothScreen (fun z => smoothScreen f hr z - A (z-x)) ht x -
    (smoothScreen f hr x - A (x-x))| ≤ _ at hb
  rw [affine_mean A ht hc x,sub_self,map_zero,sub_zero] at hb
  exact hb

theorem scaleFit.half (h : scaleFit f x s R K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hR : r ≤ R) :
    |smoothScreen f (half_pos hr) x - smoothScreen f hr x| ≤ 2 * K * r := by
  have h1 := h.twice hi hK hr (half_pos hr) hs hR (by linarith)
  have h2 := h.twice hi hK (half_pos hr) hr (by linarith) (by linarith) (by linarith)
  rw [pulse_exchange hi] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [mul_nonneg (hK) hr.le]

theorem scaleFit.step (h : scaleFit f x s R K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hR : r ≤ R) (n : ℕ) :
    |smoothScreen f (show 0 < r*(1/2:ℝ)^n by positivity) x - smoothScreen f hr x| ≤
      4 * K * (r - r*(1/2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < r*(1/2:ℝ)^n := by positivity
    have hl : 3*(r*(1/2:ℝ)^n) ≤ s := by
      nlinarith [show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)]
    have he : r*(1/2:ℝ)^(n+1) = r*(1/2:ℝ)^n /2 := by rw [pow_succ]; ring
    have hv := h.half hi hK hp hl (le_trans (mul_le_of_le_one_right hr.le
      (pow_le_one₀ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1))) hR)
    simp only [he]
    rw [abs_le] at hv ih ⊢
    constructor <;> linarith

theorem scaleFit.to_average (h : scaleFit f x s R K) (hi : Integrable f volume)
    (hx : screenPoint f x) (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) (hR : r ≤ R) :
    |f x - smoothScreen f hr x| ≤ 4 * K * r := by
  refine le_of_tendsto ((hx.limit hr).sub_const _).abs (Eventually.of_forall fun n => ?_)
  exact (h.step hi hK hr hs hR n).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (mul_nonneg (by norm_num) (hK)))

#print axioms scaleFit.twice
#print axioms scaleFit.half
#print axioms scaleFit.step
#print axioms scaleFit.to_average

end NonLocalLib.Kernel.Slicing

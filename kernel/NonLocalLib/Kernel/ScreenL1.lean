module
public import NonLocalLib.Kernel.InteriorNorm
public import NonLocalLib.Kernel.PoincarePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local test variation at a single Lebesgue point to an integral first-order oscillation bound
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

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

theorem screening.integral_bound (h : screening f x s K) (hi : Integrable f volume)
    (hx : screenPoint f x) (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) :
    (∫ z in ball x r, ‖f z - f x‖) ≤
      2 * (K * (2*r)^finrank ℝ E * r) +
        volume.real (ball x r) * (5 * rate E K * r) := by
  have hdiff := hi.sub (regular_integrable hi hr)
  have h1 := interior_norm (isOpen_ball (x := x) (ε := r)) hdiff
    (K := K * (2*r)^finrank ℝ E * r)
    (fun _ hg hk ht hb => h.test_estimate hi hK hr (by linarith) hg hk ht hb)
  have h2 (z : E) (hz : z ∈ ball x r) : ‖smoothScreen f hr z - f x‖ ≤ 5 * rate E K * r := by
    have hz' := mem_ball.mp hz
    have hp := h.to_average hi hx hK hr hs
    have hq := (h.oscillation hi hK hr hs (show z ∈ closedBall x (2*r) from
      mem_closedBall.mpr (by linarith))).trans (mul_le_mul_of_nonneg_left hz'.le (rate_nonneg E hK))
    rw [Real.norm_eq_abs,abs_le]
    rw [abs_le] at hq hp
    constructor <;> linarith
  have hf : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf' := (hi.integrableOn (s := ball x r)).sub (integrableOn_const (C := f x))
  have hc := integrable_const (μ := volume.restrict (ball x r)) (5 * rate E K * r)
  have hd := hdiff.norm.integrableOn (s := ball x r)
  refine (integral_mono_ae hf'.norm (hd.add hc) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (norm_sub_le_norm_sub_add_norm_sub (f z) (smoothScreen f hr z) (f x)).trans
      (add_le_add le_rfl (h2 z hz))
  simp only [Pi.add_apply]
  rw [integral_add hd hc,setIntegral_const,smul_eq_mul]
  exact add_le_add h1 le_rfl

#print axioms screening.integral_bound

end NonLocalLib.Kernel.Slicing

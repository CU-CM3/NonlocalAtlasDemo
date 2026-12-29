module
public import NonLocalLib.Kernel.CenteredPulse
public import NonLocalLib.Kernel.FirstOrderMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subtracting a linear function locally preserves pointwise mollification limits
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

variable {L : E →L[ℝ] ℝ}

def linearError (f : E → ℝ) (D : Set E) (x : E) (L : E →L[ℝ] ℝ) (y : E) :=
  f y - D.indicator (fun z => L (z-x)) y

theorem affine_integrable (L : E →L[ℝ] ℝ) (x : E) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) :
    Integrable (D.indicator (fun z => L (z-x))) volume :=
  ((L.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure |>.integrable_indicator ho.measurableSet

theorem linearError_mean (hi : Integrable f volume) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hr : 0 < r) (hs : closedBall x r ⊆ D) (L : E →L[ℝ] ℝ) :
    smoothScreen (linearError f D x L) hr x = smoothScreen f hr x := by
  let G := D.indicator (fun z => L (z-x))
  have hg : Integrable G volume := affine_integrable L x ho hb
  have hp (v : E → ℝ) (hv : Integrable v volume) :
      Integrable (fun z => v z * pulse E hr (x-z)) volume :=
    (pulse_data E hr).2.1.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      hv.locallyIntegrable (pulse_data E hr).1.continuous x
  have he : smoothScreen G hr x = 0 := by
    have ha := affine_mean L hr (continuous_const (y := (0:ℝ))) x
    simp only [screen_value,zero_sub,neg_mul,integral_neg,zero_mul,integral_zero,neg_eq_zero] at ha
    rw [screen_value]
    refine Eq.trans ?_ ha
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D
    · rw [show G z = L (z-x) from indicator_of_mem hz _]
    have h0 : pulse E hr (x-z) = 0 := by
      by_contra hn
      have hh := subset_tsupport _ (show x-z ∈ Function.support (pulse E hr) from hn)
      rw [(pulse_data E hr).2.2.2.2,mem_closedBall,dist_zero_right] at hh
      exact hz (hs (by rw [mem_closedBall,dist_comm,dist_eq_norm]; exact hh))
    rw [h0,mul_zero,mul_zero]
  simp only [screen_value,linearError,sub_mul]
  rw [integral_sub (hp f hi) (hp G hg)]
  exact sub_eq_self.mpr he

theorem screenPoint.subtract (h : screenPoint f x) (hi : Integrable f volume)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hx : x ∈ D) (L : E →L[ℝ] ℝ) :
    screenPoint (linearError f D x L) x := by
  obtain ⟨b,hb',hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have he : linearError f D x L x = f x := by simp [linearError,hx]
  unfold screenPoint
  rw [he]
  refine h.congr' ?_
  filter_upwards [preimage_mem_comap (gt_mem_nhds hb')] with t ht
  exact (linearError_mean hi ho hb t.property
    ((closedBall_subset_closedBall (le_of_lt ht)).trans hs) L).symm

#print axioms affine_integrable
#print axioms linearError_mean
#print axioms screenPoint.subtract

end NonLocalLib.Kernel.Slicing

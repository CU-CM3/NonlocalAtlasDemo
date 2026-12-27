module

public import NonLocalLib.Kernel.LinearEvolution
public import NonLocalLib.Kernel.SecondOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamics with a merely integrable load
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] V} {x : V} {t : ℝ} {b w : ℝ → V}


def primitive (b : ℝ → V) (s : ℝ) := ∫ r in (0:ℝ)..s, b r

omit [CompleteSpace V] in
@[simp] theorem primitive_zero (b : ℝ → V) : primitive b 0 = 0 := by simp [primitive]

omit [CompleteSpace V] in
theorem primitive_cont (ht : 0 ≤ t) (hb : IntegrableOn b (Icc 0 t) volume) :
    ContinuousOn (primitive b) (Icc 0 t) := by
  rw [← uIcc_of_le ht] at hb
  have h := intervalIntegral.continuousOn_primitive_interval hb
  rw [uIcc_of_le ht] at h
  exact h

theorem primitive_deriv (hw : ContinuousOn w (Icc 0 t)) (s : ℝ) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (primitive w) (w s) (Icc 0 t) s := by
  let _ : Fact (s ∈ Icc 0 t) := ⟨hs⟩
  have hi : IntervalIntegrable w volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hw.mono (Icc_subset_Icc_right hs.2)
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 t)
    hi (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hw _ hs)

theorem primitive_eq {f : ℝ → V} (hw : ContinuousOn w (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (w s) (Icc 0 t) s)
    (s : ℝ) (hs : s ∈ Icc 0 t) : primitive w s = f s - f 0 := by
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (fun r hr => (hd r (hsub hr)).continuousWithinAt.mono hsub) ?_ ?_
  · intro r hr
    exact (hd r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hw.mono hsub

/-- Integral form of the differential equation. Its unique solution
is obtained by solving a classical equation for the time primitive. -/
structure IntegralMotion (A : V →L[ℝ] V) (b : ℝ → V) (x : V) (t : ℝ) (w : ℝ → V) : Prop where
  cont : ContinuousOn w (Icc 0 t)
  law : ∀ s ∈ Icc 0 t, w s = x + primitive b s + A (primitive w s)

def accumulated (x : V) (b : ℝ → V) (s : ℝ) := x + primitive b s

def evolve (A : V →L[ℝ] V) (b : ℝ → V) (x : V) (s : ℝ) :=
  accumulated x b s + A (response A (accumulated x b) 0 s)

omit [CompleteSpace V] in
theorem accumulated_cont (x : V) (ht : 0 ≤ t) (hb : IntegrableOn b (Icc 0 t) volume) :
    ContinuousOn (accumulated x b) (Icc 0 t) :=
  continuousOn_const.add (primitive_cont ht hb)

theorem integral_motion (A : V →L[ℝ] V) (ht : 0 ≤ t)
    (hb : IntegrableOn b (Icc 0 t) volume) (x : V) :
    IntegralMotion A b x t (evolve A b x) := by
  have hc := accumulated_cont x ht hb
  have hl := response_solves A hc 0
  have hw : ContinuousOn (evolve A b x) (Icc 0 t) :=
    hc.add (A.continuous.comp_continuousOn (fun s hs => (hl.2 s hs).continuousWithinAt))
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (response A (accumulated x b) 0)
      (evolve A b x s) (Icc 0 t) s := by
    unfold evolve
    rw [add_comm]
    exact hl.2 s hs
  refine ⟨hw,fun s hs => ?_⟩
  rw [primitive_eq hw hd s hs,response_initial,sub_zero]
  rfl

theorem IntegralMotion.unique (hw : IntegralMotion A b x t w) (ht : 0 ≤ t)
    (hb : IntegrableOn b (Icc 0 t) volume) : EqOn w (evolve A b x) (Icc 0 t) := by
  have hs : Solves A (accumulated x b) 0 t (primitive w) := by
    refine ⟨primitive_zero _,fun s h => ?_⟩
    rw [add_comm]
    exact (show accumulated x b s + A (primitive w s) = w s from
      (hw.law s h).symm) ▸ primitive_deriv hw.cont s h
  intro s h
  rw [hw.law s h,hs.eq_response (accumulated_cont _ ht hb) h]
  rfl

theorem integral_of_classical (h : Solves A b x t w) (hb : ContinuousOn b (Icc 0 t)) :
    IntegralMotion A b x t w := by
  have hc : ContinuousOn w (Icc 0 t) := fun s hs => (h.2 s hs).continuousWithinAt
  refine ⟨hc,fun s hs => ?_⟩
  have hd := primitive_eq ((A.continuous.comp_continuousOn hc).add hb) h.2 s hs
  have hw : IntervalIntegrable w volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hc.mono (Icc_subset_Icc_right hs.2)
  have hi : IntervalIntegrable b volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hb.mono (Icc_subset_Icc_right hs.2)
  have ha : IntervalIntegrable (A ∘ w) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact (A.continuous.comp_continuousOn hc).mono (Icc_subset_Icc_right hs.2)
  unfold primitive at *
  simp only [Pi.add_apply] at hd
  rw [intervalIntegral.integral_add ha hi,h.1] at hd
  rw [← A.intervalIntegral_comp_comm hw]
  change (∫ r in (0:ℝ)..s, A (w r)) + (∫ r in (0:ℝ)..s, b r) = w s - x at hd
  rw [← sub_add_cancel (w s) x,← hd]
  abel

end NonLocalLib.Application.P10.Periodic.State

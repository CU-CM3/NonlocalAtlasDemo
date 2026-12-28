module

public import NonLocalLib.Kernel.TestedVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weak continuity up to both endpoints
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

theorem continuousTest {z : ℝ → H}
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (ha : TestedBound T a S)
    (hw : ∀ r ∈ Icc 0 T, ∀ q : H, Tendsto (fun n => ⟪w n r,q⟫) atTop (𝓝 ⟪z r,q⟫))
    {q : H} (hq : q ∈ S) : ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T) := by
  obtain ⟨K,hk,bound⟩ := ha q hq
  have h (s : ℝ) (hs : s ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖⟪z s,q⟫ - ⟪z r,q⟫‖ ≤ K * ‖s-r‖ := by
    apply le_of_tendsto (((hw s hs q).sub (hw r hr q)).norm)
    filter_upwards with n
    refine (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => ⟪w n t,q⟫) ?_ (bound n) hr hs
    intro t ht
    simpa using ((hm n).acceleration t ht).inner ℝ (hasDerivWithinAt_const t (Icc 0 T) q)
  exact (lipschitzOnWith_iff_norm_sub_le.mpr (show ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
    ‖⟪z s,q⟫ - ⟪z r,q⟫‖ ≤ (↑(⟨K,hk⟩ : NNReal) : ℝ) * ‖s-r‖ from h)).continuousOn

theorem continuousVelocity {z : ℝ → H}
    (hs : Dense S) (hc : 0 ≤ C)
    (hz : ∀ r ∈ Icc 0 T, ‖z r‖ ≤ C)
    (tests : ∀ q ∈ S, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) (y : H) :
    ContinuousOn (fun t => ⟪z t,y⟫) (Icc 0 T) := by
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε he
  obtain ⟨q,hq,dq⟩ := Metric.mem_closure_iff.mp (hs y) (ε / 3 / (C+1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ (by linarith : 0 < C+1)] at dq
  have bound (s : ℝ) (h : s ∈ Icc 0 T) : dist ⟪z s,y⟫ ⟪z s,q⟫ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_right]
    apply lt_of_le_of_lt (norm_inner_le_norm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (hz s h) (norm_nonneg (y-q)),norm_nonneg (y-q)]
  obtain ⟨δ,hd,close⟩ := Metric.continuousWithinAt_iff.mp (tests q hq t ht) (ε/3) (by positivity)
  refine ⟨δ,hd,fun s hsn hd' => ?_⟩
  exact (dist_triangle4 _ ⟪z s,q⟫ ⟪z t,q⟫ _).trans_lt (by
    rw [dist_comm ⟪z t,q⟫ ⟪z t,y⟫]
    have hh : dist ⟪z s,q⟫ ⟪z t,q⟫ < ε/3 := close hsn hd'
    linarith [bound s hsn,bound t ht])

#print axioms continuousTest
#print axioms continuousVelocity
end NonLocalLib.Kernel.Trajectory

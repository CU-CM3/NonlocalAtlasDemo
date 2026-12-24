module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stability at fixed horizon for nonlinear accelerations
-/

public section

open Set
open scoped NNReal

namespace NonLocalLib.Kernel.Trajectory

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} {F : ℝ → H → H} {K : ℝ≥0}

/-- Lift the Lipschitz estimate on acceleration to phase space and
track both position and velocity in the maximum product norm. -/
theorem phase_stability (hF : ∀ t, LipschitzWith K (F t))
    {u v w z : ℝ → H}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (F t (u t)) (Icc 0 T) t)
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (z t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F t (w t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, dist (u t, v t) (w t, z t) ≤
      dist (u 0, v 0) (w 0, z 0) * Real.exp (↑(max 1 K) * t) := by
  let G (t : ℝ) (x : H × H) := (x.2, F t x.1)
  have hg (t : ℝ) : LipschitzWith (max 1 K) (G t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _).trans
        (le_mul_of_one_le_left dist_nonneg (by simp))
    · exact ((hF t).dist_le_mul _ _).trans
        (mul_le_mul (by simp) (by rw [Prod.dist_eq]; exact le_max_left _ _)
          dist_nonneg (by positivity))
  have hder {p q : ℝ → H}
      (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (q t) (Icc 0 T) t)
      (hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (F t (p t)) (Icc 0 T) t)
      (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => (p s, q s)) (G t (p t, q t)) (Ici t) t := by
    have h := Ico_subset_Icc_self ht
    apply ((hp t h).prodMk (hq t h)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds ht.2)] with s hs hst
    exact ⟨ht.1.trans hs, le_of_lt hst⟩
  have hcont {p q : ℝ → H}
      (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (q t) (Icc 0 T) t)
      (hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (F t (p t)) (Icc 0 T) t) :
      ContinuousOn (fun s => (p s, q s)) (Icc 0 T) :=
    fun t ht => ((hp t ht).prodMk (hq t ht)).continuousWithinAt
  simpa only [sub_zero] using dist_le_of_trajectories_ODE hg (hcont hu hv)
    (hder hu hv) (hcont hw hz) (hder hw hz) le_rfl

end NonLocalLib.Kernel.Trajectory

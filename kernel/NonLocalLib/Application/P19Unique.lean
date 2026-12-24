module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.TrajectoryStability

/-!
# Uniqueness for the vector cohesive equation
-/

public section

open Set NonLocalLib.Kernel.Trajectory
open scoped NNReal

namespace NonLocalLib.Application.P19

-- claim: P19-t6-1@2
/-- Theorem 6.1, (6.1)–(6.3), PDF pp. 19–20. For fixed horizon,
deduce uniqueness of both vector displacement and velocity by
lifting the Lipschitz gradient to phase space and applying Grönwall.
The load b and restoring gradient G are divided by the mass density.
The gradient bound is an input. Construction of the vector solution,
the spatial boundary condition and the bond estimate are separate. -/
theorem uniqueMotion {d : ℕ} {D : Set (Space d)} {T : ℝ}
    {b u v w z : ℝ → Field D} {G : Field D → Field D} {K : ℝ≥0}
    (hg : LipschitzWith K G)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (b t - G (u t)) (Icc 0 T) t)
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (z t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (b t - G (w t)) (Icc 0 T) t)
    (hx : u 0 = w 0) (hy : v 0 = z 0) :
    EqOn u w (Icc 0 T) ∧ EqOn v z (Icc 0 T) := by
  have hF (t : ℝ) : LipschitzWith K (fun x => b t - G x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact hg.dist_le_mul x y
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : (u t, v t) = (w t, z t) := by
    have h := phase_stability hF hu hv hw hz t ht
    rw [hx, hy, dist_self, zero_mul] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  exact ⟨fun t ht => congrArg Prod.fst (he t ht), fun t ht => congrArg Prod.snd (he t ht)⟩

#print axioms uniqueMotion

end NonLocalLib.Application.P19

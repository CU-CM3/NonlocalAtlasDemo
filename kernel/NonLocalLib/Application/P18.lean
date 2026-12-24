module

public import NonLocalLib.Kernel.Trajectory
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# P18 · Antiplane fracture dynamics

Lipton, J. Elasticity 117 (2014), pp. 28 and 36. The modeled scalar
displacement is an L² field on a planar domain. The potential and
its gradient on the attained states are explicit data.
-/

@[expose] public section

open NonLocalLib.Kernel.Trajectory MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P18

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Field (D : Set Plane) := Lp ℝ 2 (volume.restrict D)

/-- The horizons in §4.2 start with k = 1. -/
def horizon (k : ℕ) : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹

variable {D : Set Plane} {ρ T L : ℝ} {b : ℝ → Field D}

-- claim: P18-t2-2@1
/-- Theorem 2.2, (2.11)–(2.13), p. 28. On a classical scalar L² motion,
prove the work identity with the negative load potential and a time
integral of the load derivative. The differentiable potential, equation
(2.9) including endpoints, and trajectory are inputs. This does not
construct the antiplane solution or identify its bond gradient. -/
theorem work {u v a g db : ℝ → Field D} {P : Field D → ℝ}
    (m : Motion ρ T b P u v a g)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    total ρ P u v t - ⟪b t, u t⟫ =
      (total ρ P u v 0 - ⟪b 0, u 0⟫) - ∫ r in (0 : ℝ)..t, ⟪db r, u r⟫ :=
  m.work_balance hb hd ht

#print axioms work

variable {P : ℝ → Field D → ℝ} {u v a g : ℕ → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P18-t4-1@2
/-- Theorem 4.1, (4.4), p. 36. Along the dyadic horizons, obtain one
mechanical energy bound from the equation of motion, common initial data
and the initial potential bound (4.7). A square-root estimate replaces
the Grönwall argument. The SBV proof of (4.7), existence of motions and
identification of the peridynamic derivative are not included. -/
theorem uniformEnergy (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ k, Motion ρ T b (P (horizon k)) (u k) (v k) (a k) (g k))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀)
    (hlefm : ∀ k, P (horizon k) u₀ ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ∀ t ∈ Icc 0 T, total ρ (P (horizon k)) (u k) (v k) t ≤ M := by
  refine uniform_energy (C := L + ρ / 2 * ‖v₀‖ ^ 2) hρ hb hm ?_
  intro k
  rw [total, hu k, hv k]
  exact add_le_add_left (hlefm k) _

#print axioms uniformEnergy

-- claim: P18-t4-2@2
/-- Theorem 4.2, (4.8), p. 36. The common initial potential bound
and nonnegative differentiable energies imply a single time Lipschitz
constant in scalar L² for all dyadic horizons. The equation of motion
and the initial comparison with fracture energy are hypotheses. No
small-horizon convergence or compactness is asserted. -/
theorem uniformTime (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ k, Motion ρ T b (P (horizon k)) (u k) (v k) (a k) (g k))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀)
    (hlefm : ∀ k, P (horizon k) u₀ ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖u k t - u k s‖ ≤ K * |t - s| := by
  obtain ⟨_, _, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  exact uniform_time hρ hm he

#print axioms uniformTime

end NonLocalLib.Application.P18

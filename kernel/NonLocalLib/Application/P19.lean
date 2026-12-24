module

public import NonLocalLib.Kernel.Trajectory
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# P19 · Vector cohesive dynamics

Lipton, J. Elasticity 124 (2016), pp. 151–152 and 162–163.
Unlike scalar antiplane dynamics the norm is that of the full
vector-valued L² displacement. The horizon set is arbitrary.
-/

@[expose] public section

open NonLocalLib.Kernel.Trajectory MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P19

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field {d : ℕ} (D : Set (Space d)) := Lp (Space d) 2 (volume.restrict D)

variable {d : ℕ} {D : Set (Space d)} {ρ T L : ℝ} {b : ℝ → Field D}
    {η : Set ℝ} {P : η → Field D → ℝ} {u v a g : η → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P19-t2-2@1
/-- Theorem 2.2, (2.16), p. 152. For classical motions in vector L²,
derive the common kinetic plus cohesive energy bound from the equation,
common data and initial comparison (6.10). The estimate controls the
regularized square root of twice the energy using the supremum norm
of the load. Construction of the cohesive gradient and the SBD proof
of the initial comparison are separate. -/
theorem uniformEnergy (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ ε, Motion ρ T b (P ε) (u ε) (v ε) (a ε) (g ε))
    (hu : ∀ ε, u ε 0 = u₀) (hv : ∀ ε, v ε 0 = v₀) (hlefm : ∀ ε, P ε u₀ ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε, ∀ t ∈ Icc 0 T, total ρ (P ε) (u ε) (v ε) t ≤ M := by
  refine uniform_energy (C := L + ρ / 2 * ‖v₀‖ ^ 2) hρ hb hm ?_
  intro ε
  rw [total, hu ε, hv ε]
  exact add_le_add_left (hlefm ε) _

#print axioms uniformEnergy

-- claim: P19-t2-3@1
/-- Theorem 2.3, (2.17), p. 152. A single Lipschitz constant in time
controls the full vector L² norm at every horizon in the family. Uses
nonnegative differentiable cohesive potentials, the equation along
given trajectories and (6.10). The constitutive law and passage to
the fracture limit are outside this estimate. -/
theorem uniformTime (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ ε, Motion ρ T b (P ε) (u ε) (v ε) (a ε) (g ε))
    (hu : ∀ ε, u ε 0 = u₀) (hv : ∀ ε, v ε 0 = v₀) (hlefm : ∀ ε, P ε u₀ ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖u ε t - u ε s‖ ≤ K * |t - s| := by
  obtain ⟨_, _, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  exact uniform_time hρ hm he

#print axioms uniformTime

-- claim: P19-t2-4@1
/-- Theorem 2.4, (2.18)–(2.20), p. 152. At each horizon, differentiating
the kinetic, cohesive and negative load terms and integrating in time
gives the work balance. Vector L² pairings represent the spatial
integrals. Assumes the classical motion including endpoint derivatives
and a C¹ load. Deriving (2.13) for the specific potential is not included. -/
theorem work {db : ℝ → Field D} (ε : η)
    (m : Motion ρ T b (P ε) (u ε) (v ε) (a ε) (g ε))
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    total ρ (P ε) (u ε) (v ε) t - ⟪b t, u ε t⟫ =
      (total ρ (P ε) (u ε) (v ε) 0 - ⟪b 0, u ε 0⟫) -
        ∫ r in (0 : ℝ)..t, ⟪db r, u ε r⟫ :=
  m.work_balance hb hd ht

#print axioms work

end NonLocalLib.Application.P19

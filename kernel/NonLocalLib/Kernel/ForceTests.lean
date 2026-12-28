module

public import NonLocalLib.Kernel.TestedVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From force bounds to compactness of tested velocities
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

/-- A spatial distribution bound on the internal forces controls the
derivative of each velocity pairing, with the given mass density. -/
theorem testedAcceleration (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (force : ∀ q ∈ S, ∃ M : ℝ, ∀ n, ∀ s ∈ Icc 0 T, |⟪g n s,q⟫| ≤ M) :
    TestedBound T a S := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  intro q hq
  obtain ⟨M,hM⟩ := force q hq
  refine ⟨(|L| * ‖q‖ + |M|) / ρ, by positivity,fun n s h => ?_⟩
  have hg := (hm n).equation s h
  have ht : ρ * ⟪a n s,q⟫ = ⟪b s,q⟫ - ⟪g n s,q⟫ := by
    rw [← hg,inner_add_left,real_inner_smul_left,add_sub_cancel_left]
  rw [Real.norm_eq_abs,le_div_iff₀ hρ,mul_comm,← abs_of_pos hρ,← abs_mul]
  rw [ht]
  have bh := (abs_real_inner_le_norm (b s) q).trans
    (mul_le_mul_of_nonneg_right ((hL s h).trans (le_abs_self L)) (norm_nonneg _))
  exact (abs_sub _ _).trans (add_le_add bh ((hM n s h).trans (le_abs_self M)))

#print axioms testedAcceleration
end NonLocalLib.Kernel.Trajectory

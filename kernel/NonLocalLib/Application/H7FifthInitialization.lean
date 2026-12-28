module

public import NonLocalLib.Application.H7FifthStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Solving the fully discrete weak history system for both data classes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7Continue
open Real Filter Topology Set
open scoped RealInnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {α τ t s r p C D : ℝ} {n k m : ℕ}
  {A : E →ₗ[ℝ] E} {w x y : E} {U : ℕ → E}
open NonLocalLib.Application.H7.OneSided
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X} {B : ℝ}

namespace TrialSpace

variable (G : TrialSpace E i V) [FiniteDimensional ℝ E]

/-- Weak Galerkin rows, with the leading scalar exposed and zero forcing. -/
def weakRows (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C α τ : ℝ) (n : ℕ) (U : ℕ → E) : Prop :=
  ∀ j < n, ∀ y : E,
    C*⟪U (j+1),y⟫ + τ^α * a (G.inject (U (j+1))) (G.inject y) =
      ⟪history α U (j+1),y⟫

theorem weak_iff : G.weakRows a C α τ n U ↔ Rows C α τ n (G.discrete a) U := by
  constructor
  · intro h k hk
    apply ext_inner_right ℝ
    intro y
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,G.discrete_eq,h k hk]
  · intro h k hk y
    rw [← h k hk,inner_add_left,real_inner_smul_left,real_inner_smul_left,G.discrete_eq]

theorem solve {w : E} (K : Bounds a i B) (ht : 0 < τ) (hc : 0 < C) (α : ℝ) (n : ℕ) :
    ∃ U : ℕ → E, U 0 = w ∧ G.weakRows a C α τ n U ∧
      ∀ V : ℕ → E, V 0 = w → G.weakRows a C α τ n V → ∀ j ≤ n, U j = V j := by
  obtain ⟨U,hi,hu⟩ := (G.accretive K).evolution ht hc α w n
  refine ⟨U,hi,G.weak_iff.mpr hu,?_⟩
  intro V hv he
  exact hu.unique (G.weak_iff.mp he) (G.accretive K) ht hc (hi.trans hv.symm)

-- claim: H7-t4-1@1
/-- For an energy datum in the strong domain, propagate its projected strong load.
For an arbitrary pivot datum, propagate its orthogonal projection. The scalar bound
is explicit for every positive leading coefficient; the L1 choice gives factor one. -/
theorem both_data (K : Bounds a i B) (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hc : 0 < C) (n : ℕ) (v f : H) (u : X) (hu : ∀ y, a u y = ⟪f,i y⟫) :
    (∃ U : ℕ → E, U 0 = G.ritz K u ∧ G.weakRows a C α τ n U ∧
      ∀ j ≤ n, ‖G.discrete a (U j)‖ ≤ amplification C α ^ j * ‖f‖) ∧
    (∃ W : ℕ → E, W 0 = G.project v ∧ G.weakRows a C α τ n W ∧
      ∀ j ≤ n, ‖W j‖ ≤ amplification C α ^ j * ‖v‖) := by
  have hp := zero_le_one.trans (amplification_one C α)
  constructor
  · obtain ⟨U,hi,hs,_⟩ := G.solve (w := G.ritz K u) K ht hc α n
    refine ⟨U,hi,hs,?_⟩
    intro j hj
    have h := ((G.weak_iff.mp hs).apply_operator).amplify (G.accretive K) ha ha' ht hc j hj
    rw [hi,G.strong_data K hu] at h
    exact h.trans (mul_le_mul_of_nonneg_left (G.project_norm _) (pow_nonneg hp j))
  · obtain ⟨W,hi,hs,_⟩ := G.solve (w := G.project v) K ht hc α n
    refine ⟨W,hi,hs,?_⟩
    intro j hj
    have h := (G.weak_iff.mp hs).amplify (G.accretive K) ha ha' ht hc j hj
    rw [hi] at h
    exact h.trans (mul_le_mul_of_nonneg_left (G.project_norm _) (pow_nonneg hp j))

#print axioms weak_iff
#print axioms solve
#print axioms both_data

end TrialSpace

end NonLocalLib.Application.H7.Fifth

module

public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# I7 · Error estimates for constrained discrete control
-/

public section

open NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.I7Estimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {z w p : H}

-- claim: I7-result-4@1
/-- Theorem 11, pp. 17–19. Project the continuous control into the
discrete space, use the two optimality inequalities and retain the
nonnegative state response. With half the requested positive loss in
the two auxiliary exponents, both regimes give the exponent in (50)–(51).
The projection must be admissible. The given bounds on its two errors
and on the fixed-input state and adjoint still require Sobolev and
finite element estimates on the domain. -/
theorem quasiUniform {μ s h ε P A L : ℝ} (hμ : 0 < μ) (he : 0 < ε)
    (hh : 0 < h) (small : h ≤ 1) (hp : 0 ≤ P) (ha : 0 ≤ A)
    (T : H →L[ℝ] H) (self : T.IsSymmetric) (bound : ‖T‖ ≤ L)
    (hw : w ∈ W) (f target u : H)
    (first : 0 ≤ ⟪p + μ • z, w - z⟫)
    (second : 0 ≤ ⟪T (T (f + w) - target) + μ • w, W.starProjection z - w⟫)
    (trial : ‖W.starProjection z - z‖ ≤ P * h ^ min 1 (s + 1 / 2 - ε / 2))
    (grad : ‖p + μ • z - W.starProjection (p + μ • z)‖ ≤ P * h ^ min 1 (s + 1 / 2 - ε / 2))
    (state : ‖T (f + z) - u‖ ≤ A * h ^ (1 / 2 - ε / 2 + min s (1 / 2 - ε / 2)))
    (adj : ‖T (u - target) - p‖ ≤ A * h ^ (1 / 2 - ε / 2 + min s (1 / 2 - ε / 2))) :
    ‖w - z‖ ≤ costFactor μ L * (max P A * h ^ (min (s + 1 / 2) 1 - ε)) := by
  have a := min_le_left (s + 1 / 2) (1 : ℝ)
  have b := min_le_right (s + 1 / 2) (1 : ℝ)
  have d : min (s + 1 / 2) 1 - ε ≤ min 1 (s + 1 / 2 - ε / 2) :=
    le_min (by linarith only [b, he]) (by linarith only [a, he])
  have e : min (s + 1 / 2) 1 - ε ≤ 1 / 2 - ε / 2 + min s (1 / 2 - ε / 2) := by
    rcases le_total s (1 / 2 - ε / 2) with l | r
    · rw [min_eq_left l]
      linarith only [a, he]
    · rw [min_eq_right r]
      linarith only [b]
  have cmp {X : ℝ} (hx : 0 ≤ X) (upper : X ≤ max P A)
      {r : ℝ} (hr : min (s + 1 / 2) 1 - ε ≤ r) :
      X * h ^ r ≤ max P A * h ^ (min (s + 1 / 2) 1 - ε) :=
    mul_le_mul upper (Real.rpow_le_rpow_of_exponent_ge hh small hr)
      (Real.rpow_nonneg hh.le _) (hx.trans upper)
  exact projected_rate T self hμ hw f target u first second bound
    (trial.trans (cmp hp (le_max_left _ _) d)) (grad.trans (cmp hp (le_max_left _ _) d))
    (state.trans (cmp ha (le_max_right _ _) e)) (adj.trans (cmp ha (le_max_right _ _) e))

#print axioms quasiUniform

-- claim: I7-result-5@1
/-- Theorem 12, (65)–(70), pp. 19–20. A graded-mesh error scale R
for the projection and fixed-input estimates transfers to both controls
and states in energy norm. For (65)–(66), R includes the data norm and
the factor N^(−1/2) times the absolute logarithm. J embeds the state
energy space into L². Its bound and the graded approximation estimates
remain inputs. -/
theorem gradedState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : H →L[ℝ] E) (J : E →L[ℝ] H) (self : (J.comp U).IsSymmetric)
    {μ M L R : ℝ} (hμ : 0 < μ) (uniform : ‖U‖ ≤ M) (bound : ‖J‖ ≤ L)
    (hw : w ∈ W) (f target : H) (x pₑ : E)
    (first : 0 ≤ ⟪p + μ • z, w - z⟫)
    (second : 0 ≤ ⟪J (U (J (U (f + w)) - target)) + μ • w, W.starProjection z - w⟫)
    (trial : ‖W.starProjection z - z‖ ≤ R)
    (grad : ‖p + μ • z - W.starProjection (p + μ • z)‖ ≤ R)
    (state : ‖U (f + z) - x‖ ≤ R) (adj : ‖U (J x - target) - pₑ‖ ≤ R)
    (rep : J pₑ = p) :
    ‖w - z‖ ≤ costFactor μ (L * M) * (max 1 L * R) ∧
    ‖U (f + w) - x‖ ≤ (M * (costFactor μ (L * M) * max 1 L) + 1) * R := by
  have pos := (norm_nonneg J).trans bound
  have hr := (norm_nonneg _).trans trial
  have hR : R ≤ max 1 L * R := le_mul_of_one_le_left hr (le_max_left _ _)
  have weaker {a b : E} (e : ‖a - b‖ ≤ R) : ‖J a - J b‖ ≤ max 1 L * R := by
    rw [← map_sub]
    exact (J.le_opNorm _).trans (mul_le_mul (bound.trans (le_max_right _ _)) e
      (norm_nonneg _) (pos.trans (le_max_right _ _)))
  have norm : ‖J.comp U‖ ≤ L * M :=
    (J.opNorm_comp_le U).trans (mul_le_mul bound uniform (norm_nonneg _) pos)
  subst p
  have h := projected_rate (J.comp U) self hμ hw f target (J x) first second norm
    (trial.trans hR) (grad.trans hR) (weaker state) (weaker adj)
  refine ⟨h, ?_⟩
  rw [← mul_assoc] at h
  exact state_rate U x f uniform state h

#print axioms gradedState

end NonLocalLib.Application.I7Estimates

module

public import NonLocalLib.Application.I1
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I1 · Existence in a compact parameter class

Related variational model for the 2016 published abstract. The state
estimate is reused as an independent mathematical lemma. No transfer
of the 2015 preprint's edition status is intended.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I1Minimum

open NonLocalLib.Kernel.Variational

-- claim: I1-result-1@1
/-- Take the coefficient space to be a nonempty compact metric class.
Under uniform coercivity and Lipschitz dependence of the diffusion
forms on the coefficients, the observed state has a best fit to any
given target. Compactness of the original admissible functions,
the weighted nonlocal identities, and finite element rates are separate. -/
theorem bestFit {C E H : Type*} [MetricSpace C] [CompactSpace C] [Nonempty C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : C → E →L[ℝ] E →L[ℝ] ℝ) (hA : ∀ p, IsCoercive (A p))
    (f : StrongDual ℝ E) (J : E →L[ℝ] H) (target : H)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (lo : ∀ p v, c * ‖v‖^2 ≤ A p v v)
    (diff : ∀ p q v w, |A p v w - A q v w| ≤ L * dist p q * ‖v‖ * ‖w‖) :
    let u := fun p => solve (A p) (hA p) f
    ∃ p : C, ∀ q : C, ‖J (u p) - target‖^2 ≤ ‖J (u q) - target‖^2 := by
  intro u
  have hl : LipschitzWith ⟨‖f‖ / c^2 * L, by positivity⟩ u := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm]
    have h := NonLocalLib.Application.I1.stateSensitivity (A p) (A q) (hA p) (hA q) f hc
      (mul_nonneg hL (show 0 ≤ dist p q from dist_nonneg)) (lo p) (lo q) (diff p q)
    exact h.trans_eq (mul_assoc _ _ _).symm
  have hJ : Continuous (fun p => ‖J (u p) - target‖^2) :=
    ((J.continuous.comp hl.continuous).sub continuous_const).norm.pow 2
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hJ.continuousOn
  exact ⟨p, fun q => hp (Set.mem_univ q)⟩
#print axioms bestFit

end NonLocalLib.Application.I1Minimum

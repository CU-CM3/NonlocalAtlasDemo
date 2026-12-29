module
public import NonLocalLib.Application.P18LocalBudget
public import NonLocalLib.Kernel.AffineParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Test the true linear remainder against a derivative in any direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {p : Body 2} {r t : ℝ} {φ : Body 2 → ℝ}

theorem test_remainder (s : Variation D J u) (x p : Body 2)
    (hg : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hd : tsupport φ ⊆ D) :
    -(∫ y, linearError (D.indicator u) D x (innerSL ℝ (s.grad x)) y * fderiv ℝ φ y p) =
      (∫ y in D, ⟪s.grad y - s.grad x,p⟫ * φ y) +
        ∫ y in J, s.amplitude y * ⟪s.normal y,p⟫ * φ y ∂surface 1 (Body 2) := by
  have h := weak_axes s.integrable s.density s.cover s.finite hg hc
    (fun i => s.weak _ ((NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one i)
      φ hg hc hd) p
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hg.continuous
  have h1 := (Integrable.inner_const (𝕜 := ℝ) s.density p).mul_bdd
    hg.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have h2 := ((hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc).const_mul
    ⟪s.grad x,p⟫).integrableOn (s := D)
  rw [local_linear_parts s.domain s.integrable hg hc hd]
  simp only [inner_sub_left,sub_mul,innerSL_apply_apply]
  rw [integral_sub h1 h2]
  linarith

theorem small_remainder (s : Variation D J u)
    (hx : x ∈ D) (hd : closedBall x t ⊆ D)
    (hg : ∀ r, 0 < r → r ≤ t →
      (∫ y in closedBall x r, ‖gradientExt s y - gradientExt s x‖) ≤ K/2 * r^finrank ℝ (Body 2))
    (hj : ∀ r, 0 < r → r ≤ t →
      (jumpCharge s).real (closedBall x r) ≤ K/2 * r^finrank ℝ (Body 2)) :
    screening (linearError (D.indicator u) D x (innerSL ℝ (s.grad x))) x t K := by
  intro r hr hr' φ hc hs M hM hm p
  have hk : HasCompactSupport φ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hu := (closedBall_subset_closedBall hr').trans hd
  rw [← abs_neg,test_remainder s x p hc hk (hs.trans hu)]
  refine (abs_add_le _ _).trans ((add_le_add (bulk_action s p hx hu hs hm)
    (jump_action s p hs hm)).trans ?_)
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hM
  exact (add_le_add (hg r hr hr') (hj r hr hr')).trans_eq (by ring)

#print axioms test_remainder
#print axioms small_remainder

end NonLocalLib.Application.P18.ScalarSections

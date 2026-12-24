module

public import NonLocalLib.Application.L1RadialRows
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L1 · A forward inverse for the learned sign-changing operator

You et al., arXiv:2005.10076v1, pp. 7–10, formulas (3.4) and
(3.10)–(3.12). The strict inequality in (3.10) is essential to
this estimate. No assertion is made about the budget endpoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L1.Constrained
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.KernelPerturbation

variable {d n : ℕ} {δ κ G : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem positive_profile (hδ : 0 < δ) {C : ℕ → ℝ} (hc : ∀ i ≤ n, 0 ≤ C i)
    (x y : E) : 0 ≤ learned d n δ C x y := by
  unfold learned correction
  split
  next h =>
    apply div_nonneg _ (by positivity)
    exact profile_nonneg ⟨div_nonneg dist_nonneg hδ.le,(div_le_one hδ).mpr h⟩ n
      (fun i hi => div_nonneg (hc i hi) (by norm_num))
  exact le_rfl

-- claim: L1-result-1@2
/-- Forward well-posedness for the Bernstein kernels (3.11)–(3.12) under
the strict norm budget (3.10). Both weak forms are constructed on the
entire L² space before restriction to the given closed constraint.
The base Poincaré inequality is the input (3.4), interpreted on that
constraint. The inverse estimate is uniform over continuous loads. -/
theorem bernstein_inverse (hd : 0 < δ) (C D : ℕ → ℝ) (hc : ∀ i ≤ n, 0 ≤ C i)
    (Ω : Set E) [IsFiniteMeasure (volume.restrict Ω)]
    (W : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (closed : IsClosed (W : Set (Lp ℝ 2 (volume.restrict Ω))))
    (hk : 0 < κ) (hg : 0 ≤ G)
    (base : ∀ u : W, (∫ x in Ω, (u.val x)^2) ≤
      κ * energy (volume.restrict Ω) (learned d n δ C) u.val)
    (hs : ∀ᵐ x ∂volume.restrict Ω, |∫ y in Ω, learned d n δ D x y| ≤ G)
    (budget : mass d n δ D + G < 1 / (2*κ)) (f : StrongDual ℝ W) :
    (∀ x y, 0 ≤ learned d n δ C x y) ∧
    (∃! u : W, ∀ v : W, weakForm (volume.restrict Ω) (learned d n δ C)
      (learned d n δ D) u.val v.val = f v) ∧
    ∀ u : W, (∀ v : W, weakForm (volume.restrict Ω) (learned d n δ C)
      (learned d n δ D) u.val v.val = f v) →
      ‖u‖ ≤ ‖f‖ / ((1-2*(mass d n δ D+G)*κ)*κ⁻¹) := by
  obtain ⟨B,r⟩ := base_rows (Ω:=Ω) hd C n
  have a : 0 ≤ mass d n δ D := integral_nonneg (fun _ => abs_nonneg _)
  exact ⟨positive_profile hd hc,
    invertible r (radial_row hd D hs) W closed hk (add_nonneg a hg) budget base f⟩

#print axioms bernstein_inverse

end NonLocalLib.Application.L1.Constrained

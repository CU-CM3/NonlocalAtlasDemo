module

public import NonLocalLib.Kernel.OptimalityStability
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control and state errors with a changing feasible subspace

The restricted variational inequality is tested against the orthogonal
projection of the original optimum. This retains the beneficial square
of the state response instead of estimating the entire adjoint difference
by its norm. The consistency term is evaluated at the fixed control.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Optimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} {z w p : H} {W : Submodule ℝ H} [W.HasOrthogonalProjection]

private theorem young (x y : H) (hμ : 0 < μ) :
    -(2 * ⟪x, y⟫) ≤ ‖x‖ ^ 2 / μ + μ * ‖y‖ ^ 2 := by
  have h := real_inner_le_norm (-x) y
  rw [inner_neg_left, norm_neg] at h
  rw [← sub_le_iff_le_add, le_div_iff₀ hμ]
  linarith only [mul_le_mul_of_nonneg_right h hμ.le, sq_nonneg (‖x‖ - μ * ‖y‖)]

theorem projected_energy (T : H →L[ℝ] H) (self : T.IsSymmetric)
    (hμ : 0 < μ) (hw : w ∈ W) (G D : H)
    (first : 0 ≤ ⟪G, w - z⟫)
    (second : 0 ≤ ⟪G + D + μ • (w - z) + T (T (w - z)), W.starProjection z - w⟫) :
    μ * ‖w - z‖ ^ 2 + ‖T (w - W.starProjection z)‖ ^ 2 ≤
      μ * ‖W.starProjection z - z‖ ^ 2 + ‖T (W.starProjection z - z)‖ ^ 2 +
      2 * ‖G - W.starProjection G‖ * ‖W.starProjection z - z‖ + ‖D‖ ^ 2 / μ := by
  let e := w - W.starProjection z
  let d := W.starProjection z - z
  have split : w - z = e + d := (sub_add_sub_cancel _ _ _).symm
  have orth (x : H) (mem : x ∈ W) : ⟪d, x⟫ = 0 := by
    unfold d
    rw [← neg_sub, inner_neg_left, W.starProjection_inner_eq_zero z x mem, neg_zero]
  have od : ⟪d, e⟫ = 0 := orth e (W.sub_mem hw (W.starProjection_apply_mem z))
  have og : ⟪G, d⟫ ≤ ‖G - W.starProjection G‖ * ‖d‖ := by
    apply le_trans _ (real_inner_le_norm _ _)
    rw [inner_sub_left, real_inner_comm d (W.starProjection G), orth _ (W.starProjection_apply_mem G), sub_zero]
  have square : ‖w - z‖ ^ 2 = ‖e‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [split, add_comm, norm_add_sq_real, od]
    ring
  have pair : ⟪T (T (e + d)), e⟫ = ‖T e‖ ^ 2 + ⟪T d, T e⟫ := by
    have h : ⟪T (T (e + d)), e⟫ = ⟪T (e + d), T e⟫ := self _ _
    rw [h, map_add, inner_add_left, real_inner_self_eq_norm_sq]
  rw [split, inner_add_right] at first
  rw [split, show W.starProjection z - w = -e from (neg_sub _ _).symm, inner_neg_right,
    inner_add_left, pair, inner_add_left, inner_add_left, real_inner_smul_left,
    inner_add_left, od, add_zero, real_inner_self_eq_norm_sq] at second
  have y := young (T d) (T e) zero_lt_one
  rw [div_one, one_mul] at y
  rw [square]
  change μ * (‖e‖ ^ 2 + ‖d‖ ^ 2) + ‖T e‖ ^ 2 ≤
    μ * ‖d‖ ^ 2 + ‖T d‖ ^ 2 + 2 * ‖G - W.starProjection G‖ * ‖d‖ + ‖D‖ ^ 2 / μ
  linarith only [first, second, og, y, young D e hμ]

def costFactor (μ L : ℝ) := Real.sqrt ((μ + L ^ 2 + 2 + (L + 1) ^ 2 / μ) / μ)

/-- A uniform error scale for both projection errors and the two fixed
source consistency errors. Forcing f may be nonzero. -/
theorem projected_rate (T : H →L[ℝ] H) (self : T.IsSymmetric)
    (hμ : 0 < μ) (hw : w ∈ W) (f target u : H)
    (first : 0 ≤ ⟪p + μ • z, w - z⟫)
    (second : 0 ≤ ⟪T (T (f + w) - target) + μ • w, W.starProjection z - w⟫)
    {L R : ℝ} (bound : ‖T‖ ≤ L)
    (trial : ‖W.starProjection z - z‖ ≤ R)
    (grad : ‖p + μ • z - W.starProjection (p + μ • z)‖ ≤ R)
    (state : ‖T (f + z) - u‖ ≤ R) (adj : ‖T (u - target) - p‖ ≤ R) :
    ‖w - z‖ ≤ costFactor μ L * R := by
  let G := p + μ • z
  let D := T (T (f + z) - target) - p
  have pos := (norm_nonneg T).trans bound
  have hr := (norm_nonneg _).trans trial
  have eq : G + D + μ • (w - z) + T (T (w - z)) =
      T (T (f + w) - target) + μ • w := by
    simp only [D, G, map_add, map_sub, smul_sub]
    abel
  rw [← eq] at second
  have energy := projected_energy T self hμ hw G D first second
  have norm (v : H) (hv : ‖v‖ ≤ R) : ‖T v‖ ≤ L * R :=
    (T.le_opNorm _).trans (mul_le_mul bound hv (norm_nonneg _) pos)
  have hd : ‖D‖ ≤ (L + 1) * R := by
    have split : D = T (T (f + z) - u) + (T (u - target) - p) := by
      simp only [D, map_sub]
      abel
    rw [split, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm _ state) adj)
  have sq : μ * ‖w - z‖ ^ 2 ≤
      μ * R ^ 2 + (L * R) ^ 2 + 2 * R * R + ((L + 1) * R) ^ 2 / μ := by
    refine le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy.trans ?_)
    apply add_le_add
    · apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) trial 2) hμ.le)
          (pow_le_pow_left₀ (norm_nonneg _) (norm _ trial) 2)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left grad zero_le_two) trial
          (norm_nonneg _) (by positivity)
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) hμ.le
  unfold costFactor
  apply le_of_sq_le_sq _ (by positivity)
  have hc : 0 ≤ (μ + L ^ 2 + 2 + (L + 1) ^ 2 / μ) / μ := by positivity
  rw [mul_pow, Real.sq_sqrt hc, div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
  exact sq.trans_eq (by ring)

theorem state_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : H →L[ℝ] E) (x : E) (f : H)
    {R M D : ℝ} (uniform : ‖U‖ ≤ M) (state : ‖U (f + z) - x‖ ≤ R)
    (control : ‖w - z‖ ≤ D * R) :
    ‖U (f + w) - x‖ ≤ (M * D + 1) * R := by
  have eq : U (f + w) - x = U (w - z) + (U (f + z) - x) := by
    rw [map_sub, map_add, map_add]
    abel
  rw [eq, add_mul, one_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((U.le_opNorm _).trans
    (mul_le_mul uniform control (norm_nonneg _) ((norm_nonneg _).trans uniform))) state)

end NonLocalLib.Kernel.Optimality

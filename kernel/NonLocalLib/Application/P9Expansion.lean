module

public import NonLocalLib.Application.P9
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P9 · Cancellation and a uniform Taylor remainder

Emmrich and Weckner (2007), Theorem 3.2, pp. 859–861.
The radial coefficient is extended by zero outside the horizon.
The index n equals the Taylor order m minus two.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P9Expansion
open NonLocalLib.Application.P9 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Rank-one bond action, including its two powers of bond length. -/
def term (K : ℝ → ℝ) (R : V d → V d) (z : V d) :=
  (K ‖z‖ * ⟪z, R z⟫) • z

theorem odd (K : ℝ → ℝ) {R : V d → V d} (h : ∀ z, R (-z) = -R z) :
    (∫ z, term K R z) = 0 := by
  have he (z : V d) : term K R (-z) = -term K R z := by
    simp only [term, norm_neg, h, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
  let Q : V d ≃ₗᵢ[ℝ] V d := LinearIsometryEquiv.neg ℝ
  have hi : (∫ z, term K R (-z)) = ∫ z, term K R z :=
    Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding (term K R)
  simp_rw [he, integral_neg] at hi
  have ht : (2 : ℝ) • (∫ z, term K R z) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hi
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

theorem remainder {δ A : ℝ} (hA : 0 ≤ A)
    {K : ℝ → ℝ} (hK : ∀ r, δ < r → K r = 0)
    (hi : Integrable (fun z : V d => |K ‖z‖| * ‖z‖^4))
    (n : ℕ) {R : V d → V d}
    (hr : ∀ z, ‖z‖ ≤ δ → ‖R z‖ ≤ A*‖z‖^(n+2)) :
    ‖∫ z, term K R z‖ ≤ A*δ^n * ∫ z : V d, |K ‖z‖| * ‖z‖^4 := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards with z
  rcases le_or_gt ‖z‖ δ with hz | hz
  · rw [term, norm_smul, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |K ‖z‖| * (‖z‖ * (A * ‖z‖^(n+2))) * ‖z‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hr z hz) (norm_nonneg _))) (abs_nonneg _))
              (norm_nonneg _)
      _ = A * ‖z‖^n * (|K ‖z‖| * ‖z‖^4) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) hA)
        (by positivity)
  · simp [term, hK _ hz]

-- claim: P9-t3-2@1
/-- Theorem 3.2, nonnegative kernel case, including (3.6). From a
common fourth moment bound, a uniform order n+2 Taylor remainder and
a sequence of positive horizons, obtain the little-o estimate uniformly
on V₀. Take n=0 for convergence after identifying the quadratic term.
The Taylor hypothesis, Navier tensor calibration and explicit higher
coefficients are external. -/
theorem uniform {D : Set (V d)} {δ A : ℕ → ℝ} {K : ℕ → ℝ → ℝ}
    {R : ℕ → V d → V d → V d} {B : ℝ} (n : ℕ)
    (hδ : ∀ j, 0 < δ j) (hA : ∀ j, 0 ≤ A j) (hl : Tendsto A atTop (𝓝 0))
    (hK : ∀ j r, δ j < r → K j r = 0) (hp : ∀ j r, 0 ≤ K j r)
    (hi : ∀ j, Integrable (fun z : V d => K j ‖z‖ * ‖z‖^4))
    (hm : ∀ j, (∫ z : V d, K j ‖z‖ * ‖z‖^4) ≤ B)
    (hr : ∀ j x, x ∈ D → ∀ z, ‖z‖ ≤ δ j → ‖R j x z‖ ≤ A j * ‖z‖^(n+2)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ D,
      ‖∫ z, term (K j) (R j x) z‖ ≤ ε * δ j ^ n := by
  intro ε hε
  have hzero : Tendsto (fun j => A j * B) atTop (𝓝 0) := by
    simpa using hl.mul_const B
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with j hj x hx
  have h := remainder (δ := δ j) (d := d) (hA j) (hK j)
    (by simpa only [abs_of_nonneg (hp j _)] using hi j) n (hr j x hx)
  simp_rw [abs_of_nonneg (hp j _)] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (hm j)
    (mul_nonneg (hA _) (pow_nonneg (hδ j).le n))).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hj.le (pow_nonneg (hδ j).le n)
#print axioms uniform

end NonLocalLib.Application.P9Expansion

module

public import NonLocalLib.Application.P19
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation bound through projected cohesive energies
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P19

variable {d : ℕ} {δ R K : ℝ} {f : ℝ → ℝ}

/-- Use the chord between zero and one on small stretches, and
the displacement bound for the saturated part of the law. -/
theorem axial_control (hf : ConcaveOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (h0 : f 0 = 0) (h1 : 0 < f 1) {q l : ℝ} (hl : 0 < l) (hu : l ≤ 1)
    (hq : |q| ≤ 2 * R) :
    q ^ 2 ≤ (1 + 4 * R ^ 2) / f 1 * f (q ^ 2 / l) := by
  let s := q ^ 2 / l
  have hs : 0 ≤ s := div_nonneg (sq_nonneg _) hl.le
  have hf0 : 0 ≤ f s := h0.ge.trans (hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  rcases le_total s 1 with h | h
  · have hu' : q ^ 2 ≤ s := le_div_iff₀ hl |>.mpr (mul_le_of_le_one_right (sq_nonneg _) hu)
    have hchord := hf.2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs (sub_nonneg.mpr h) (by ring)
    simp only [smul_eq_mul, h0, mul_zero, add_zero, mul_one] at hchord
    exact (mul_le_mul_of_nonneg_right hu' h1.le).trans
      (hchord.trans (le_mul_of_one_le_left hf0 (le_add_of_nonneg_right (by positivity))))
  · have hq' : q ^ 2 ≤ 4 * R ^ 2 := by
      calc
        _ = |q| ^ 2 := (sq_abs q).symm
        _ ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
        _ = _ := by ring
    exact mul_le_mul (hq'.trans (le_add_of_nonneg_left zero_le_one))
      (hm zero_le_one hs h) h1.le (by positivity)

/-- Coordinates are the scaled bond and the center, in that order. -/
def jump (δ : ℝ) (u : Space d → Space d) (z : Space d × Space d) : Space d :=
  u (z.2 + δ • z.1) - u z.2

def axial (δ : ℝ) (u : Space d → Space d) (z : Space d × Space d) : ℝ :=
  ⟪jump δ u z, ‖z.1‖⁻¹ • z.1⟫

def bondCost (δ : ℝ) (f : ℝ → ℝ) (u : Space d → Space d) (z : Space d × Space d) : ℝ :=
  f (axial δ u z ^ 2 / (δ * ‖z.1‖))

/-- The bond measure incorporates the fixed unit-ball normalization. -/
def cohesive (μ : Measure (Space d × Space d)) (δ : ℝ)
    (f : ℝ → ℝ) (u : Space d → Space d) : ℝ :=
  (∫ z, bondCost δ f u z ∂μ) / δ

-- claim: P19-t6-3@1
/-- Theorem 6.3, (6.14) and Lemma 6.2, PDF pp. 21–23. Derive the
full squared translation bound from the projected coercivity (6.15),
using concavity below unit stretch and monotonicity above. The bond
measure represents the weighted scaled coordinates. It is supported
off the diagonal in the closed unit ball. R bounds both endpoint
displacements. The constants use 4 R² from the triangle inequality.
Integrability and the nonlocal Korn estimate are inputs. The result
does not assert a uniform Korn constant as the horizon varies. -/
theorem translation_bound (μ : Measure (Space d × Space d)) (u : Space d → Space d)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hf : ConcaveOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (h0 : f 0 = 0) (h1 : 0 < f 1) (hK : 0 ≤ K)
    (hb : ∀ᵐ z ∂μ, 0 < ‖z.1‖ ∧ ‖z.1‖ ≤ 1 ∧ ‖u z.2‖ ≤ R ∧ ‖u (z.2 + δ • z.1)‖ ≤ R)
    (hi : Integrable (bondCost δ f u) μ)
    (hj : Integrable (fun z => ‖jump δ u z‖ ^ 2) μ)
    (hax : AEStronglyMeasurable (fun z => axial δ u z ^ 2) μ)
    (hc : (∫ z, ‖jump δ u z‖ ^ 2 ∂μ) ≤ K * ∫ z, axial δ u z ^ 2 ∂μ) :
    (∫ z, ‖jump δ u z‖ ^ 2 ∂μ) ≤
      δ * (K / f 1 + (4 * K / f 1) * R ^ 2) * cohesive μ δ f u := by
  let c := (1 + 4 * R ^ 2) / f 1
  have hq : ∀ᵐ z ∂μ, |axial δ u z| ≤ ‖jump δ u z‖ := by
    filter_upwards [hb] with z hz
    unfold axial
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hz.1.ne', mul_one]
  have ha : Integrable (fun z => axial δ u z ^ 2) μ := by
    refine hj.mono' hax ?_
    filter_upwards [hq] with z hz
    simpa only [Real.norm_eq_abs, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hl : (∫ z, axial δ u z ^ 2 ∂μ) ≤ ∫ z, c * bondCost δ f u z ∂μ := by
    apply integral_mono_ae ha (hi.const_mul c)
    filter_upwards [hb, hq] with z hz hqz
    apply axial_control hf hm h0 h1 (mul_pos hδ hz.1)
      ((mul_le_of_le_one_right hδ.le hz.2.1).trans hδ₁)
    rw [two_mul]
    exact hqz.trans ((norm_sub_le _ _).trans (add_le_add hz.2.2.2 hz.2.2.1))
  refine (hc.trans (mul_le_mul_of_nonneg_left hl hK)).trans_eq ?_
  rw [integral_const_mul, cohesive]
  unfold c
  field_simp

#print axioms translation_bound

end NonLocalLib.Application.P19

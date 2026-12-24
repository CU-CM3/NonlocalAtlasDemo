module

public import NonLocalLib.Application.P19
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory NonLocalLib.Kernel
open scoped RealInnerProductSpace ENNReal

namespace NonLocalLib.Application.P19Slice

open NonLocalLib.Application.P19

-- claim: P19-t6-8@1
/-- Theorem 6.8, derivative assertion for differentiable displacements.
On a line, the projected derivative equals the symmetric strain contracted
twice against the line direction. The matrix-transpose pairing for the
symmetric strain is given. Approximate differentiability, singular parts
and the characterization of SBD by slices remain open. -/
theorem lineDerivative {d : ℕ} {u : Space d → Space d} {e y : Space d} {t : ℝ}
    {A E : Space d →L[ℝ] Space d} (hu : HasFDerivAt u A (y + t • e))
    (hE : ∀ p q, 2 * ⟪E p,q⟫ = ⟪A p,q⟫ + ⟪A q,p⟫) :
    HasDerivAt (fun s : ℝ => ⟪u (y + s • e),e⟫) ⟪E e,e⟫ t := by
  have hl : HasDerivAt (fun s : ℝ => y + s • e) e t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add y)
  have h := (hu.comp_hasDerivAt t hl).inner ℝ (hasDerivAt_const t e)
  have eq : ⟪A e,e⟫ = ⟪E e,e⟫ := by linarith [hE e e]
  simpa only [Function.comp_def, inner_zero_right, zero_add, eq] using h
#print axioms lineDerivative

variable {h A B : ℝ} {u d f : ℝ → ℝ}

/-- The square of the mean cannot exceed the mean square on a finite bond. -/
theorem incrementSquare (hh : 0 < h) (t : ℝ)
    (hi : IntegrableOn (fun r => d (t+r)) (Icc 0 h))
    (hj : IntegrableOn (fun r => d (t+r)^2) (Icc 0 h))
    (hd : (∫ r in Icc 0 h, d (t+r)) = u (t+h) - u t) :
    h * ((u (t+h) - u t)/h)^2 ≤ ∫ r in Icc 0 h, d (t+r)^2 := by
  let m := (u (t+h) - u t)/h
  have hc : Integrable (fun _ : ℝ => m^2) (volume.restrict (Icc 0 h)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hl : (∫ r in Icc 0 h, 2*m*d (t+r) - m^2) ≤ ∫ r in Icc 0 h, d (t+r)^2 := by
    apply integral_mono ((hi.const_mul (2*m)).sub hc) hj
    intro r
    dsimp
    nlinarith [sq_nonneg (d (t+r)-m)]
  rw [integral_sub (hi.const_mul (2*m)) hc, integral_const_mul, hd, setIntegral_const,
    Real.volume_real_Icc, sub_zero, max_eq_left hh.le, smul_eq_mul] at hl
  have he : 2 * m * (u (t+h) - u t) - h * m^2 = h * m^2 := by
    unfold m
    field_simp
    ring
  rw [he] at hl
  exact hl

/-- Each jump is charged over an interval of length h. -/
def charge (h B j : ℝ) := (Icc (j-h) j).indicator (fun _ => B/h)

def cost (h : ℝ) (f u : ℝ → ℝ) (t : ℝ) :=
  f (h * ((u (t+h) - u t)/h)^2) / h

-- claim: P19-t6-9@1
/-- Theorem 6.9, (6.119)–(6.126), finite-jump slices on the whole
line. A is the tangent slope at zero, B the saturation bound. Use
the fundamental theorem only on intervals missing the finite jump set.
Includes overlapping jump intervals and the translation calculation
in (6.125). Integrability is assumed. For domain slices the extension
and any boundary jumps must be justified separately. -/
theorem sliceUpper (J : Finset ℝ) (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : ∀ r : ℝ, 0 ≤ r → f r ≤ A*r)
    (hs : ∀ r : ℝ, 0 ≤ r → f r ≤ B)
    (hi : ∀ t, IntegrableOn (fun r => d (t+r)) (Icc 0 h))
    (hj : ∀ t, IntegrableOn (fun r => d (t+r)^2) (Icc 0 h))
    (hd : ∀ t, (∀ j ∈ J, j ∉ Icc t (t+h)) →
      (∫ r in Icc 0 h, d (t+r)) = u (t+h) - u t)
    (hf : Integrable (cost h f u))
    (hprod : Integrable (Function.uncurry (fun t r : ℝ => d (t+r)^2))
      (volume.prod (volume.restrict (Icc 0 h)))) :
    (∫ t, cost h f u t) ≤ A * (∫ r, d r ^ 2) + J.card * B := by
  have hc (j : ℝ) (_ : j ∈ J) : Integrable (charge h B j) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const measure_Icc_lt_top.ne)
  have he (j : ℝ) : (∫ t, charge h B j t) = B := by
    unfold charge
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      sub_sub_cancel, max_eq_left hh.le, smul_eq_mul, mul_div_cancel₀ _ hh.ne']
  let g := fun t : ℝ => ∫ r in Icc 0 h, d (t+r)^2
  have hg : Integrable g := hprod.integral_prod_left
  have hG : (∫ t, g t) = h * ∫ t, d t ^ 2 := by
    unfold g
    rw [integral_integral_swap hprod]
    have ht (r : ℝ) : (∫ t, d (t+r)^2) = ∫ t, d t ^ 2 :=
      integral_add_right_eq_self (fun x => d x ^ 2) r
    simp_rw [ht]
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hh.le, smul_eq_mul]
  have hu : (∫ t, cost h f u t) ≤
      ∫ t, A/h * g t + ∑ j ∈ J, charge h B j t := by
    refine integral_mono hf ((hg.const_mul _).add (integrable_finsetSum J hc)) ?_
    intro t
    have h₀ : 0 ≤ h * ((u (t+h)-u t)/h)^2 := mul_nonneg hh.le (sq_nonneg _)
    have hz (j : ℝ) (_ : j ∈ J) : 0 ≤ charge h B j t := by
      unfold charge
      exact indicator_nonneg (fun _ _ => div_nonneg hb hh.le) _
    by_cases hit : ∀ j ∈ J, j ∉ Icc t (t+h)
    · have hi' := incrementSquare hh t (hi t) (hj t) (hd t hit)
      refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg hz)
      have he' := div_le_div_of_nonneg_right
        ((ht _ h₀).trans (mul_le_mul_of_nonneg_left hi' ha)) hh.le
      exact he'.trans_eq (by unfold g; ring)
    · push Not at hit
      obtain ⟨j,hj',hℓ,hr⟩ := hit
      have H : charge h B j t = B/h := indicator_of_mem
        (show t ∈ Icc (j-h) j from ⟨by linarith, hℓ⟩) _
      have hn : 0 ≤ g t := integral_nonneg (fun _ => sq_nonneg _)
      refine le_add_of_nonneg_of_le (mul_nonneg (div_nonneg ha hh.le) hn) ?_
      exact (div_le_div_of_nonneg_right (hs _ h₀) hh.le).trans
        (H.ge.trans (Finset.single_le_sum hz hj'))
  rw [integral_add (hg.const_mul _) (integrable_finsetSum J hc),
    integral_const_mul, integral_finsetSum J hc, hG] at hu
  simp_rw [he, Finset.sum_const, nsmul_eq_mul] at hu
  exact hu.trans_eq (by field_simp)
#print axioms sliceUpper

end NonLocalLib.Application.P19Slice

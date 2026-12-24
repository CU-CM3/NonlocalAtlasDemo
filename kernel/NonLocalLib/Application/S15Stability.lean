module

public import NonLocalLib.Application.S15
public import NonLocalLib.Kernel.PairedStencil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Inversion and consistency for the quadrature rule

Du, Tao, Tian and Yang, published version (2019), pages 611–617.
https://doi.org/10.1093/imanum/dry011

The pair convention includes both signs for every displacement.
The operator used here is the negative of the diffusion operator.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15Stability

open MeasureTheory NonLocalLib.Application.S15 NonLocalLib.Kernel
open PairedStencil DiscreteComparison SymmetricMoments

variable {X I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Geometric realization of the full stencil with the integrated basis.
R is a common squared-radius bound for interior and exterior nodes. -/
structure Data (G : Grid X I D) (μ : Measure (D → ℝ)) (φ : I → (D → ℝ) → ℝ)
    (R : ℝ) : Prop where
  moment : IdentityMoment μ
  nonzero : ∀ i, lengthSq (G.offset i) ≠ 0
  integrable : ∀ i, Integrable (fun y => φ i y * W y) μ
  nonnegative : ∀ i y, 0 ≤ φ i y
  reproduce : ∀ᵐ y ∂μ, ∑ i, oneNorm (G.offset i) * φ i y = oneNorm y
  formula : G.weight = weights μ φ G.offset
  radius : ∀ x, lengthSq (G.point x) ≤ R
  plus : ∀ x ∈ G.inside, ∀ i, G.point (G.neighbor x (i,true)) = G.point x + G.offset i
  minus : ∀ x ∈ G.inside, ∀ i, G.point (G.neighbor x (i,false)) = G.point x - G.offset i

variable {G : Grid X I D} {μ : Measure (D → ℝ)} {φ : I → (D → ℝ) → ℝ} {R : ℝ}

omit [Nonempty D] in
theorem Data.trace (h : Data G μ φ R) :
    ∑ i, G.weight i * lengthSq (G.offset i) = (Fintype.card D : ℝ) := by
  rw [h.formula]
  simpa only [Quadrature.eval, mul_one] using
    discreteTrace h.moment h.nonzero h.integrable h.reproduce

theorem Data.grid (h : Data G μ φ R) : G.Control R := by
  refine ⟨?_, h.radius, h.plus, h.minus, ?_⟩
  · intro i
    rw [h.formula, weights]
    have hl (z : D → ℝ) : 0 ≤ lengthSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm (z : D → ℝ) : 0 ≤ oneNorm z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine div_nonneg (mul_nonneg ?_ (hm _)) (hl _)
    exact integral_nonneg fun y => mul_nonneg (h.nonnegative i y) (div_nonneg (hl _) (hm _))
  · rw [h.trace]
    have hn : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
    linarith

variable [DecidableEq X]

-- claim: S15-result-2@2
/-- Lemma 3.4. For a finite set of free nodes, every load has a unique
solution with zero exterior data. Its maximum norm is controlled by R+1
times the load bound. This constant does not involve the spacing or the
horizon. The geometric embedding, nonnegative weighted basis interpolation,
full pairs and the continuum second moment are inputs. The positivity,
discrete trace, quadratic comparison barrier and inverse follow from them. -/
theorem inverse_bound (h : Data G μ φ R) (f : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ G.inside, |f x| ≤ B) :
    ∃! u, Solves G.inside G.row G.neighbor (fun _ => 0) f (fun _ => 0) u ∧
      ∀ x ∈ G.inside, |u x| ≤ (R + 1) * B := by
  obtain ⟨u, hu, uniq⟩ := h.grid.solve f (fun _ => 0)
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => uniq v hv.1⟩
  have e := h.grid.error u (fun _ => 0) hB hu.2
  have z (x : X) : G.apply (fun _ => 0) x = 0 := by simp [apply_eq]
  have r (x : X) (hx : x ∈ G.inside) : G.apply u x = f x := (hu.1 x hx).2
  simpa only [sub_zero] using e (fun x hx => by rw [z, sub_zero, r x hx]; exact hf x hx)

-- claim: S15-result-4@2
/-- Theorem 3.8. From the integral representation of the residual with
the pointwise weighted interpolation estimate C h² |z|², integrate
against the possibly singular kernel, then invert the quadrature operator
by comparison. Both grid functions have the same prescribed exterior data.
The cell interpolation estimate for a C⁴ solution is an input. -/
theorem nonlocal_error (h : Data G μ φ R) (u v : X → ℝ) (err : X → (D → ℝ) → ℝ)
    (step C : ℝ) (hC : 0 ≤ C) (he : ∀ x ∉ G.inside, u x = v x)
    (hint : ∀ x ∈ G.inside, Integrable (err x) μ)
    (hr : ∀ x ∈ G.inside, G.apply u x - G.apply v x = ∫ z, err x z ∂μ)
    (hi : ∀ x ∈ G.inside, ∀ᵐ z ∂μ, |err x z| ≤ (C * step ^ 2) * lengthSq z) :
    ∀ x ∈ G.inside, |u x - v x| ≤ (R + 1) * (C * step ^ 2 * Fintype.card D) := by
  apply h.grid.error u v (by positivity) he
  have hz : Integrable (fun z => lengthSq z) μ := by
    simp only [lengthSq, sq]
    exact integrable_finsetSum _ (fun i _ => h.moment.integrable i i)
  intro x hx
  rw [hr x hx]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae (hint x hx).abs (hz.const_mul (C * step ^ 2)) (hi x hx)).trans_eq ?_
  rw [integral_const_mul, h.moment.trace, mul_one]

-- claim: S15-result-5@2
/-- Theorem 3.10. The local load is the exact quadratic part on the
stencil. Assume the central Taylor remainder is bounded by C |z|⁴
and the squared displacement by A (δ² + h²). Using positivity and the
computed discrete trace yields a joint bound without a mesh-ratio condition.
Constructing the extension and deriving the fourth-order remainder from
its derivatives are separate analytical steps. -/
theorem poisson_error (h : Data G μ φ R) (u v : X → ℝ) (poly : X → I → ℝ)
    (step δ C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (he : ∀ x ∉ G.inside, u x = v x)
    (hs : ∀ i, lengthSq (G.offset i) ≤ A * (δ ^ 2 + step ^ 2))
    (hf : ∀ x ∈ G.inside, G.apply u x = ∑ i, G.weight i * poly x i)
    (ht : ∀ x ∈ G.inside, ∀ i,
      |poly x i - (2 * v x - v (G.neighbor x (i,true)) - v (G.neighbor x (i,false)))| ≤
        C * lengthSq (G.offset i) ^ 2) :
    ∀ x ∈ G.inside, |u x - v x| ≤
      (R + 1) * ((C * (A * (δ ^ 2 + step ^ 2))) * Fintype.card D) := by
  apply h.grid.error u v (by positivity) he
  intro x hx
  rw [hf x hx, apply_eq, ← Finset.sum_sub_distrib, ← h.trace, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ lengthSq (G.offset i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← mul_sub, abs_mul, abs_of_nonneg (h.grid.positive i)]
  refine (mul_le_mul_of_nonneg_left (ht x hx i) (h.grid.positive i)).trans ?_
  have e := mul_le_mul_of_nonneg_right (hs i) hn
  convert mul_le_mul_of_nonneg_left e (mul_nonneg (h.grid.positive i) hC) using 1 <;> ring

#print axioms inverse_bound
#print axioms nonlocal_error
#print axioms poisson_error

end NonLocalLib.Application.S15Stability

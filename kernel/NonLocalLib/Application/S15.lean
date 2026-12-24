module

public import NonLocalLib.Kernel.SymmetricMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# S15 · Quadratic reproduction in several dimensions

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625,
§3.2 and Lemma 3.5 on p. 613. https://doi.org/10.1093/imanum/dry011

The kernel and ball restriction are absorbed into the positive measure μ.
We work with the symmetric differences displayed at the start of §3.2.
For u(x) = xᵀMx they expand to 2 zᵀMz. Thus, with identity second moment,
both values are twice the trace. The printed final trace in (3.9) needs a
separate factor convention check. We address equality of the two operators.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15

open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def oneNorm (y : κ → ℝ) : ℝ := ∑ k, |y k|

/-- The weight from (3.3), with Lean's zero value at the origin. -/
def W (y : κ → ℝ) : ℝ := lengthSq y / oneNorm y

/-- The integrated interpolation coefficient from (3.5) in displacement
coordinates, with the center omitted from the finite index type. -/
def beta (μ : Measure (κ → ℝ)) (φ : ι → (κ → ℝ) → ℝ) (i : ι) : ℝ :=
  ∫ y, φ i y * W y ∂μ

def weights (μ : Measure (κ → ℝ)) (φ : ι → (κ → ℝ) → ℝ) (z : ι → κ → ℝ) (i : ι) : ℝ :=
  beta μ φ i * oneNorm (z i) / lengthSq (z i)

/-- The continuum moment identity used in the proof of Lemma 3.5,
including integrability for all the monomials needed in the expansion. -/
structure IdentityMoment [DecidableEq κ] (μ : Measure (κ → ℝ)) : Prop where
  integrable : ∀ k l : κ, Integrable (fun y => y k * y l) μ
  entry : ∀ k l : κ, (∫ y, y k * y l ∂μ) = if k = l then 1 else 0

lemma oneNorm_mul_W (y : κ → ℝ) : oneNorm y * W y = lengthSq y := by
  by_cases hy : oneNorm y = 0
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun k => |y k|) (fun _ _ => abs_nonneg _)).mp hy
    have hz (k : κ) : y k = 0 := abs_eq_zero.mp (h k (Finset.mem_univ k))
    simp [hy, lengthSq, hz]
  · exact mul_div_cancel₀ _ hy

variable [DecidableEq κ] {μ : Measure (κ → ℝ)} {φ : ι → (κ → ℝ) → ℝ} {z : ι → κ → ℝ}

lemma IdentityMoment.trace (hμ : IdentityMoment μ) :
    (∫ y, lengthSq y ∂μ) = Fintype.card κ * (1 : ℝ) := by
  simp only [lengthSq, sq]
  rw [integral_finsetSum _ (fun k _ => hμ.integrable k k)]
  simp [hμ.entry]

/-- Reproduction of the piecewise linear ℓ¹ norm transfers the continuum
trace to the effective node weights. No quadrature moments are assumed. -/
theorem discreteTrace (hμ : IdentityMoment μ) (hz : ∀ i, lengthSq (z i) ≠ 0)
    (hi : ∀ i, Integrable (fun y => φ i y * W y) μ)
    (hφ : ∀ᵐ y ∂μ, ∑ i, oneNorm (z i) * φ i y = oneNorm y) :
    Quadrature.eval Finset.univ (weights μ φ z) (fun i => lengthSq (z i)) =
      Fintype.card κ * (1 : ℝ) := by
  calc
    _ = ∑ i, oneNorm (z i) * beta μ φ i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weights, div_mul_cancel₀ _ (hz i), mul_comm]
    _ = ∫ y, ∑ i, oneNorm (z i) * (φ i y * W y) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (oneNorm (z i)))]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ = ∫ y, lengthSq y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hφ] with y hy
      simp only [← mul_assoc, ← Finset.sum_mul, hy, oneNorm_mul_W]
    _ = _ := hμ.trace

theorem continuumValue (hμ : IdentityMoment μ) (M : κ → κ → ℝ) (x : κ → ℝ) :
    (∫ y, quadratic M (x + y) + quadratic M (x - y) - 2 * quadratic M x ∂μ) =
      ∑ k, 2 * M k k * 1 := by
  have hterm (k l : κ) : Integrable (fun y => 2 * M k l * (y k * y l)) μ :=
    (hμ.integrable k l).const_mul _
  simp only [quadratic_pair]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hterm k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hterm k l)]
  simp [integral_const_mul, hμ.entry, mul_ite]

-- claim: S15-result-3@1
/-- For the symmetric operators in §3.2, integrated basis weights reproduce
every quadratic on a full stencil. We supply the continuum identity moment,
integrability of the weighted basis, exact ℓ¹ interpolation, nonzero offsets
and reindexings for reflections and coordinate exchanges. We derive the
entire discrete tensor from these hypotheses. Their realization on the
paper's Cartesian mesh remains to be checked. Equality is proved with
u(x) = xᵀMx, which gives twice the trace under the displayed pair convention.
The additional printed coefficient in (3.9) is not asserted. -/
theorem quadraticExactness (hμ : IdentityMoment μ) (hz : ∀ i, lengthSq (z i) ≠ 0)
    (hi : ∀ i, Integrable (fun y => φ i y * W y) μ)
    (hφ : ∀ᵐ y ∂μ, ∑ i, oneNorm (z i) * φ i y = oneNorm y)
    (hs : AxisSymmetric (weights μ φ z) z) (M : κ → κ → ℝ) (x : κ → ℝ) :
    Quadrature.eval Finset.univ (weights μ φ z) (fun i =>
      quadratic M (x + z i) + quadratic M (x - z i) - 2 * quadratic M x) =
    ∫ y, quadratic M (x + y) + quadratic M (x - y) - 2 * quadratic M x ∂μ :=
  (hs.quadratic_eval (discreteTrace hμ hz hi hφ) M x).trans (continuumValue hμ M x).symm

#print axioms discreteTrace
#print axioms quadraticExactness

end NonLocalLib.Application.S15

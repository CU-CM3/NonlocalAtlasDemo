module

public import NonLocalLib.Application.N10Overlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy of a graded nodal family

Use a coordinate isometry. For a nonlocal form bᵢ(z) is the difference
of a hat function on a pair z = (x,y) and the singular kernel belongs to
μ. At most the hats at x and y contribute. Individual energy bounds are
on each hat separately, not on a linear combination of hats.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N10.Scaling

structure Family (E ι Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (A D : E →ₗ[ℝ] E) (d s lo hi M c C : ℝ) where
  coeff : E → ι → ℝ
  b : ι → Ω → ℝ
  h : ι → ℝ
  critical : E → ℝ
  mesh : ∀ i, lo ≤ h i ∧ h i ≤ hi
  norm : ∀ x, ⟪x,x⟫ = ∑ i, (coeff x i)^2
  form : ∀ x, ⟪A x,x⟫ = ∫ z, (∑ i, coeff x i * b i z)^2 ∂μ
  diagonal : ∀ x, ⟪D x,x⟫ = ∑ i, (coeff x i)^2 * ∫ z, (b i z)^2 ∂μ
  joint : ∀ x, Integrable (fun z => (∑ i, coeff x i * b i z)^2) μ
  single : ∀ i, Integrable (fun z => (b i z)^2) μ
  locality : ∀ᵐ z ∂μ, ∃ I : Finset ι, (I.card : ℝ) ≤ M ∧ ∀ i, i ∉ I → b i z = 0
  hat : ∀ i, (∫ z, (b i z)^2 ∂μ) ≤ C * (h i)^(d-2*s)
  reference : ∀ x, (∑ i, ((h i)^(d-2*s) * (coeff x i)^2) ^ (d/(d-2*s))) ^
    ((d-2*s)/d) ≤ critical x
  embedding : ∀ x, c * critical x ≤ ⟪A x,x⟫

variable {E ι Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {A D : E →ₗ[ℝ] E} {d s lo hi M c C : ℝ}

namespace Family

variable (T : Family E ι Ω μ A D d s lo hi M c C)

def mass (x : E) := ∑ i, (T.h i)^(d-2*s) * (T.coeff x i)^2

lemma size (hl : 0 < lo) (hd : 2*s < d) (x : E) :
    lo^(d-2*s) * ⟪x,x⟫ ≤ T.mass x ∧ T.mass x ≤ hi^(d-2*s) * ⟪x,x⟫ := by
  rw [T.norm,Finset.mul_sum,Finset.mul_sum]
  have hp : 0 ≤ d-2*s := by linarith
  constructor
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hl.le (T.mesh i).1 hp) (sq_nonneg _)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hl.le.trans (T.mesh i).1) (T.mesh i).2 hp) (sq_nonneg _)

lemma comparison (x : E) :
    ⟪A x,x⟫ ≤ M * ⟪D x,x⟫ ∧ ⟪D x,x⟫ ≤ C * T.mass x := by
  rw [T.form,T.diagonal,mass]
  refine ⟨overlap _ _ (T.joint x) T.single T.locality,?_⟩
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (T.hat i) (sq_nonneg _)).trans_eq (by ring)

lemma lower (hl : 0 < lo) (hs : 0 < s) (hd : 2*s < d) (hc : 0 < c)
    (x : E) : c * T.mass x ≤ (Fintype.card ι : ℝ) ^ (2*s/d) * ⟪A x,x⟫ := by
  have b : T.mass x ≤ (Fintype.card ι : ℝ) ^ (2*s/d) * T.critical x := by
    refine (loss (fun i => (T.h i)^(d-2*s) * (T.coeff x i)^2) ?_ hs hd).trans
      (mul_le_mul_of_nonneg_left (T.reference x) (by positivity))
    intro i
    have h := hl.trans_le (T.mesh i).1
    positivity
  refine (mul_le_mul_of_nonneg_left b hc.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (T.embedding x) (by positivity)

end Family
end NonLocalLib.Application.N10.Scaling

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · a geometrically regularized cell-pair model

Compare two probability measures: the exact normalized measure
and a positive quadrature rule. The proof uses only moment
exactness. Geometric decay is proved for a resolvent integrand,
without assuming analytic continuation of a fractional FE kernel.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
namespace NonLocalLib.Application.N11.Rule

def resolvent (x : ℝ) := 1/(1-x)
def expansion (n : ℕ) (x : ℝ) := ∑ j ∈ range n, x^j

theorem remainder {x q : ℝ} (hx : |x| ≤ q) (hq : q < 1) (n : ℕ) :
    |resolvent x - expansion n x| ≤ q^n/(1-q) := by
  have hp : 0 < 1-x := by linarith [(abs_le.mp hx).2]
  have e : resolvent x - expansion n x = x^n/(1-x) := by
    unfold expansion resolvent
    have p := geom_sum_mul x n
    field_simp
    linarith
  rw [e,abs_div,abs_pow,abs_of_pos hp]
  calc
    _ ≤ q^n/(1-x) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx n) hp.le
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg _).trans hx) _)
      (by linarith) (by linarith [(abs_le.mp hx).2])

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : ℝ} {k : ℕ}

/-- Exactness on all moments before index 2k. -/
structure Exact (μ ν : Measure ℝ) (k : ℕ) : Prop where
  left : ∀ j < 2*k, Integrable (fun x => x^j) μ
  right : ∀ j < 2*k, Integrable (fun x => x^j) ν
  matchMoment : ∀ j < 2*k, (∫ x, x^j ∂μ) = ∫ x, x^j ∂ν

theorem local_bound (h : ∀ᵐ x ∂μ, |x| ≤ q) (hq : q < 1)
    (i : ∀ j < 2*k, Integrable (fun x => x^j) μ) :
    |(∫ x, resolvent x ∂μ) - ∑ j ∈ range (2*k), ∫ x, x^j ∂μ| ≤ q^(2*k)/(1-q) := by
  have hi (j : ℕ) (hj : j ∈ range (2*k)) := i j (mem_range.mp hj)
  have he : Integrable (expansion (2*k)) μ := integrable_finsetSum _ hi
  have hm : AEStronglyMeasurable resolvent μ :=
    ((measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have major : ∀ᵐ x ∂μ, ‖resolvent x - expansion (2*k) x‖ ≤ q^(2*k)/(1-q) := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    exact remainder hx hq _
  have hr : Integrable resolvent μ := by
    have j : Integrable (fun x => resolvent x - expansion (2*k) x) μ :=
      (integrable_const _).mono' (hm.sub he.aestronglyMeasurable) major
    have hj : Integrable (resolvent - expansion (2*k)) μ := j
    simpa only [sub_add_cancel] using hj.add he
  rw [←integral_finsetSum _ hi]
  change |(∫ x, resolvent x ∂μ) - ∫ x, expansion (2*k) x ∂μ| ≤ _
  rw [←integral_sub hr he,←Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le (integrable_const _) major

theorem compare (e : Exact μ ν k) (hq : q < 1)
    (a : ∀ᵐ x ∂μ, |x| ≤ q) (b : ∀ᵐ x ∂ν, |x| ≤ q) :
    |(∫ x, resolvent x ∂μ) - ∫ x, resolvent x ∂ν| ≤ 2*(q^(2*k)/(1-q)) := by
  have l := abs_le.mp (local_bound a hq e.left)
  have r := abs_le.mp (local_bound b hq e.right)
  have v := sum_congr (s₁ := range (2*k)) rfl (fun j hj =>
    e.matchMoment j (mem_range.mp hj))
  rw [v] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- claim: N11-t9@1
/-- A positive quadrature model with degree 2k−1 exactness.
For normalized arguments bounded by q below one, the weighted
error has the scale h^(2−2s) q^(2k). Taking q as a size-to-
distance ratio gives a separated-pair model. The actual triangle
and triangle–edge integrands and their analytic domains are not
identified with this resolvent. -/
theorem geometric_error (e : Exact μ ν k) (hq : q < 1)
    (a : ∀ᵐ x ∂μ, |x| ≤ q) (b : ∀ᵐ x ∂ν, |x| ≤ q)
    {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |h^(2-2*s) * (∫ x, resolvent x ∂μ) - h^(2-2*s) * (∫ x, resolvent x ∂ν)| ≤
    h^(2-2*s) * (2/(1-q)) * q^(2*k) := by
  rw [←mul_sub,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _)]
  refine (mul_le_mul_of_nonneg_left (compare e hq a b)
    (Real.rpow_pos_of_pos hh _).le).trans_eq ?_
  ring

#print axioms geometric_error
end NonLocalLib.Application.N11.Rule

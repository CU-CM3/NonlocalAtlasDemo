module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-dimensional trace bound for the S03 abstract

Averaging on [ax,bx] shrinks the interaction range to zero at the
endpoint. The proof uses the continuous divided difference v about
the endpoint, so the singular quotients become bounded on a rectangle.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NonLocalLib.Application.S03

variable {a b r : ℝ} {v : ℝ → ℝ}

/-- Bond energy for a radius proportional to the distance from zero. -/
def bonds (u : ℝ → ℝ) (a b r : ℝ) :=
  ∫ x in (0 : ℝ)..r, ∫ y in a * x..b * x, (u y - u x) ^ 2 / x ^ 3

/-- The rescaled L² term costs at most a factor t, including t = 0. -/
theorem contraction (hv : Continuous v) (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..r, (t * v (t * x)) ^ 2) ≤ t * (∫ x in (0 : ℝ)..r, v x ^ 2) := by
  have scaled := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := r) (fun x => v x ^ 2) t
  rw [smul_eq_mul, mul_zero] at scaled
  have le : (∫ x in (0 : ℝ)..t * r, v x ^ 2) ≤ ∫ x in (0 : ℝ)..r, v x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (mul_nonneg ht.1 hr)
      (mul_le_of_le_one_left hr ht.2) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hv.pow 2).intervalIntegrable _ _)
  simp_rw [mul_pow, intervalIntegral.integral_const_mul]
  rw [sq t, mul_assoc, scaled]
  exact mul_le_mul_of_nonneg_left le ht.1

/-- Young's inequality in polynomial form for one dilation. -/
private theorem one_scale (hv : Continuous v) (hr : 0 ≤ r)
    {A : ℝ} (hp : 0 < A) (hl : A < 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * A * (2 - A) * (∫ x in (0 : ℝ)..r, v x ^ 2) ≤
      2 * A * (2 + A) * (∫ x in (0 : ℝ)..r, (t * v (t * x) - v x) ^ 2) +
      (2 - A) * (2 + A) * (t * ∫ x in (0 : ℝ)..r, v x ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (contraction hv hr ht)
    (show 0 ≤ (2 - A) * (2 + A) from mul_nonneg (sub_nonneg.mpr hl.le) (by positivity))
  apply le_trans _ (add_le_add_right h _)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_mono_on hr
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro x _
      linarith only [sq_nonneg ((2 + A) * (t * v (t * x)) - 2 * A * v x)]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Explicit Hardy constant independent of the interval length. -/
def factor (a b : ℝ) := 4 * (2 + (a + b)) / ((b - a) * (2 - (a + b)) ^ 2)

private theorem rectangle (hv : Continuous v) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∫ x in (0 : ℝ)..r, v x ^ 2) ≤ factor a b *
      (∫ x in (0 : ℝ)..r, ∫ t in a..b, (t * v (t * x) - v x) ^ 2) := by
  let H := ∫ x in (0 : ℝ)..r, v x ^ 2
  let D (t x : ℝ) := (t * v (t * x) - v x) ^ 2
  let A := a + b
  have hp : 0 < A := by unfold A; linarith
  have hl : A < 2 := by unfold A; linarith
  have pair : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 r))) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := 0) (b := r)))).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have iD : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..r, D t x) volume a b := by
    simp_rw [intervalIntegral.integral_of_le hr]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr pair.integral_prod_left
  have swap : (∫ t in a..b, ∫ x in (0 : ℝ)..r, D t x) =
      ∫ x in (0 : ℝ)..r, ∫ t in a..b, D t x := by
    simp_rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hab.le]
    exact integral_integral_swap pair
  have averaged : (∫ _t in a..b, 2 * A * (2 - A) * H) ≤
      ∫ t in a..b, 2 * A * (2 + A) * (∫ x in (0 : ℝ)..r, D t x) +
        (2 - A) * (2 + A) * (t * H) := by
    apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((iD.const_mul _).add (Continuous.intervalIntegrable (by fun_prop) _ _))
    intro t ht
    exact one_scale hv hr hp hl ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (iD.const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_id, swap] at averaged
  change H ≤ (4 * (2 + A) / ((b - a) * (2 - A) ^ 2)) *
    (∫ x in (0 : ℝ)..r, ∫ t in a..b, D t x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sub_pos.mpr hab) (sq_pos_of_pos (sub_pos.mpr hl)))]
  apply le_of_mul_le_mul_left _ hp
  unfold A at averaged ⊢
  linarith only [averaged]

/-- Rescale y = tx inside each row before estimating the Hardy term.
The continuous representative at x = 0 avoids a boundary singularity. -/
theorem hardy (u : ℝ → ℝ) (hu : Continuous u) (hd : DifferentiableAt ℝ u 0)
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∫ x in (0 : ℝ)..r, dslope u 0 x ^ 2) ≤ factor a b * bonds u a b r := by
  have hv : Continuous (dslope u 0) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hu.continuousOn, hd⟩)
  refine (rectangle hv hr.le ha hab hb).trans_eq ?_
  congr 1
  unfold bonds
  apply intervalIntegral.integral_congr_Ioo_of_le hr.le
  intro x hx
  have scaled := intervalIntegral.smul_integral_comp_mul_right
    (a := a) (b := b) (fun y => (u y - u x) ^ 2 / x ^ 3) x
  dsimp only
  rw [← scaled, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have eq (z : ℝ) : z * dslope u 0 z = u z - u 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope u 0 z
  have diff : u (t * x) - u x = x * (t * dslope u 0 (t * x) - dslope u 0 x) := by
    linarith only [eq (t * x), eq x]
  dsimp only
  rw [diff]
  have pos : x ≠ 0 := hx.1.ne'
  field_simp

-- claim: S03-result-1@2
/-- One-dimensional trace model for the abstract, using the Hardy
estimate of Proposition 3.1 in the separate 2017 author manuscript.
For a continuous function differentiable at zero, bound its endpoint
value by the bulk L² norm and shrinking-range bond energy. The higher
dimensional fractional trace and extension to completed spaces remain
open. -/
theorem trace (u : ℝ → ℝ) (hu : Continuous u) (hd : DifferentiableAt ℝ u 0)
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    r * u 0 ^ 2 ≤ 2 * (∫ x in (0 : ℝ)..r, u x ^ 2) +
      2 * r ^ 2 * (factor a b * bonds u a b r) := by
  have hv : Continuous (dslope u 0) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hu.continuousOn, hd⟩)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
    (hardy u hu hd hr ha hab hb) (by positivity : 0 ≤ 2 * r ^ 2)) _)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add,
    show r * (u 0) ^ 2 = ∫ _x in (0 : ℝ)..r, u 0 ^ 2 by simp]
  · apply intervalIntegral.integral_mono_on hr.le intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    have eq : x * dslope u 0 x = u x - u 0 := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope u 0 x
    have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2)
      (sq_nonneg (dslope u 0 x))
    rw [← mul_pow, eq] at le
    linarith only [le, sq_nonneg (2 * u x - u 0)]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

#print axioms hardy
#print axioms trace

end NonLocalLib.Application.S03

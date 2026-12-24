module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# G1 · Prediction from the observed neighbors

Buades, Coll and Morel (2005), p. 514, Theorem 5.6. The patch excludes
the center. Independence is imposed between the center noise and the
joint information in the clean image and the noisy patch. The identities
are almost sure, as appropriate for conditional expectations.
-/

public section
namespace NonLocalLib.Application.G1Patch
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

variable {Ω : Type*} {m H J : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem noise_zero (hm : m ≤ H) (hH : H ≤ m₀) (hJ : J ≤ m₀)
    (ind : Indep J H P) {A B G : Ω → ℝ}
    (am : StronglyMeasurable[J] A) (bm : StronglyMeasurable[J] B)
    (gm : StronglyMeasurable[H] G)
    (ai : Integrable A P) (bi : Integrable B P) (gi : Integrable (G * B) P)
    (az : P[A] = 0) (bz : P[B] = 0) :
    P[A + G * B | m] =ᵐ[P] 0 := by
  have zero : P[A + G * B | H] =ᵐ[P] 0 := by
    filter_upwards [condExp_add ai gi H,condExp_indep_eq hJ hH am ind,
      condExp_indep_eq hJ hH bm ind,condExp_mul_of_stronglyMeasurable_left gm gi bi]
      with x add ea eb mul
    simp only [add,Pi.add_apply,ea,mul,Pi.mul_apply,eb,az,bz,mul_zero,add_zero,Pi.zero_apply]
  apply (condExp_condExp_of_le hm hH).symm.trans
  apply (condExp_congr_ae (m := m) zero).trans
  simp

theorem conditional_risk (hm : m ≤ m₀) {U Y : Ω → ℝ}
    (hu : MemLp U 2 P) (hy : MemLp Y 2 P) (my : StronglyMeasurable[m] Y) :
    let M := P[U | m]
    P[(U-Y)^2 | m] =ᵐ[P] P[(U-M)^2 | m] + (M-Y)^2 := by
  intro M
  let D := U-M
  let E := M-Y
  have mm : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  have m2 : MemLp M 2 P := hu.condExp one_le_two
  have d2 : MemLp D 2 P := hu.sub m2
  have e2 : MemLp E 2 P := m2.sub hy
  have dc : P[D | m] =ᵐ[P] 0 := by
    have H := condExp_sub (hu.integrable one_le_two) (m2.integrable one_le_two) m
    rw [condExp_of_stronglyMeasurable hm mm (m2.integrable one_le_two)] at H
    simpa [D,M] using H
  have di : Integrable (D^2) P := d2.integrable_sq
  have ei : Integrable (E^2) P := e2.integrable_sq
  have ii : Integrable (D * (E + E)) P := d2.integrable_mul (e2.add e2)
  have em : StronglyMeasurable[m] E := mm.sub my
  have orth : P[D * (E+E) | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (em.add em) ii
      (d2.integrable one_le_two),dc] with x h z
    simp only [h, Pi.mul_apply, z, Pi.zero_apply,zero_mul]
  have algebra : (U-Y)^2 = D^2 + D * (E+E) + E^2 := by
    unfold D E
    ring
  rw [algebra]
  have ee : P[E^2 | m] = E^2 :=
    condExp_of_stronglyMeasurable hm (by simpa [sq] using em.mul em) ei
  filter_upwards [condExp_add (di.add ii) ei m, condExp_add di ii m,orth] with x h h' z
  simp only [h,ee,Pi.add_apply,h',z,Pi.zero_apply,add_zero]
  rfl

-- claim: G1-t5-6@2
/-- Theorem 5.6 with joint signal/patch exogeneity. The observation
has the same conditional mean as the clean center. For any square-
integrable predictor measurable from the patch, the conditional
excess risk equals its squared distance from this mean almost surely.
Integrating yields the global least-squares comparison. -/
theorem prediction (hm : m ≤ H) (hH : H ≤ m₀) (hJ : J ≤ m₀)
    (ind : Indep J H P) (U A B : Ω → ℝ) (g : ℝ → ℝ)
    (hu : MemLp U 2 P) (um : Measurable[H] U) (gm : Measurable g)
    (am : StronglyMeasurable[J] A) (bm : StronglyMeasurable[J] B)
    (ai : Integrable A P) (bi : Integrable B P) (gi : Integrable ((g ∘ U) * B) P)
    (az : P[A] = 0) (bz : P[B] = 0) :
    let M := P[U | m]
    P[U + A + (g ∘ U) * B | m] =ᵐ[P] M ∧
    ∀ Y : Ω → ℝ, MemLp Y 2 P → StronglyMeasurable[m] Y →
      P[(U-Y)^2 | m] =ᵐ[P] P[(U-M)^2 | m] + (M-Y)^2 ∧
      (∫ x, (U x - M x)^2 ∂P) ≤ ∫ x, (U x - Y x)^2 ∂P := by
  intro M
  constructor
  · have nz := noise_zero hm hH hJ ind am bm (gm.comp um).stronglyMeasurable ai bi gi az bz
    rw [add_assoc]
    filter_upwards [condExp_add (hu.integrable one_le_two) (ai.add gi) m,nz] with x h z
    simp only [h,Pi.add_apply,z,Pi.zero_apply,add_zero]
    rfl
  intro Y hy my
  have eq := conditional_risk (hm.trans hH) hu hy my
  refine ⟨eq,?_⟩
  have le : P[(U-M)^2 | m] ≤ᵐ[P] P[(U-Y)^2 | m] := by
    filter_upwards [eq] with x hx
    rw [hx,Pi.add_apply]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h := integral_mono_ae integrable_condExp integrable_condExp le
  rw [integral_condExp (hm.trans hH), integral_condExp (hm.trans hH)] at h
  exact h

#print axioms prediction

end NonLocalLib.Application.G1Patch

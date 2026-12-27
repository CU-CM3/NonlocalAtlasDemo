module

public import NonLocalLib.Application.C7InteriorEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Transfer of the fractional Korn estimate to translated fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}


/-- The estimates allow additional nonnegative interactions off the cone.
The convention r=0 denotes the infinite horizon. -/
structure Law (s b : ℝ) (k : E → ℝ) : Prop where
  pos : 0 < s
  small : s < 1
  bound : 0 < b
  meas : Measurable k
  nn : ∀ z, 0 ≤ k z
  even : ∀ z, k (-z) = k z
  upper : ∀ z, k z ≤ b * radial s z
  lower : ∃ (Λ : Set E) (a r : ℝ), Cone Λ ∧ 0 < a ∧ 0 ≤ r ∧
    ∀ z ∈ Λ, (r = 0 ∨ ‖z‖ < r) → a * radial s z ≤ k z

theorem cost_meas (hm : Measurable k) (u : Fields E E) : Measurable (cost k u) := by
  unfold cost
  simpa only [real_inner_self_eq_norm_sq,Pi.mul_def] using hm.mul (bond_meas u u)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem calc_korn {A B D x y : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hy : 0 ≤ y)
    (h : x ≤ A*B + A*(D*y)) : x ≤ (A+A*D)*(B+y) := by
  nlinarith only [h, mul_nonneg hA.le hy,mul_nonneg (mul_nonneg hA.le hD) hB]

theorem Law.korn [Nontrivial E] (K : Law s b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Fields E E, Admits k u →
      Integrable (bulk s u) ∧ (∫ z, bulk s u z) ≤ C * (form k u u + ‖u‖^2) := by
  obtain ⟨Λ,a,r,hΛ,ha,hr,hl⟩ := K.lower
  obtain ⟨_,A,_,hA,_,_,H⟩ := C7Korn.fractional_korn hΛ K.pos K.small ha K.bound
  let D := C7Korn.decay E s r
  have hD : 0 ≤ D := by
    unfold D C7Korn.decay beta
    split
    · exact le_rfl
    exact mul_nonneg (by norm_num) (integral_nonneg (tail_nonneg s r))
  refine ⟨A+A*D,by positivity,fun u hu => ?_⟩
  have h := (H r hr k K.meas K.nn K.upper hl u
    (Lp.stronglyMeasurable u).measurable (sq_int u).1).2.1
  have hf : 0 ≤ form k u u := by rw [form_diag]; exact integral_nonneg (cost_nn K.nn _)
  change _ ≤ _ + ENNReal.ofReal A * ENNReal.ofReal (D * mass u) at h
  rw [energy_bulk,energy_form K.nn hu,mass,(sq_int u).2,← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have nn := Eventually.of_forall (f := ae (volume : Measure E)) (bulk_nn s u)
  have hi : Integrable (bulk s u) :=
    ⟨(bulk_meas _ _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact ⟨hi,calc_korn hA hf hD (sq_nonneg _) h⟩

theorem Law.admits (K : Law s b k) (hi : Integrable (bulk s u)) : Admits k u := by
  apply (hi.const_mul b).mono_nonneg (cost_meas K.meas u).aestronglyMeasurable
    (Eventually.of_forall (cost_nn K.nn _))
  filter_upwards with z
  unfold bulk cost
  rw [← mul_assoc]
  exact mul_le_mul (K.upper z) (pow_le_pow_left₀ (norm_nonneg _) (bond_le _ _) 2)
    (sq_nonneg _) (mul_nonneg K.bound.le (radial_nonneg _ _))

#print axioms Law.korn

end NonLocalLib.Application.C7.Interior

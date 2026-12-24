module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# H4 · The half-order clock and a Dirichlet eigenmode

Meerschaert, Nane and Vellaisamy, Ann. Probab. 37 (2009),
PDF pp. 21–23 and 26, DOI 10.1214/08-AOP426. The model uses
the journal text at the indexed URL without a byte-level match
against the archived digest.
-/

public section
namespace NonLocalLib.Application.H4Brownian
open Real MeasureTheory Set

-- claim: H4-t4-1@1
/-- Fold the transition density of a Brownian clock of variance
2t onto the positive half-line, as in (4.2). Here g is the killed
semigroup evaluated at a fixed spatial point. The inverse stable
clock law and the spatial equation are separate steps. -/
theorem folded (g : ℝ → ℝ) {t : ℝ}
    (hi : Integrable (fun x : ℝ =>
      g |x| * (exp (-(x^2)/(4*t)) / (2*√(π*t))))) :
    (∫ x : ℝ, g |x| * (exp (-(x^2)/(4*t)) / (2*√(π*t)))) =
      ∫ x in Ioi (0:ℝ), g x * (exp (-(x^2)/(4*t)) / √(π*t)) := by
  let H := fun x : ℝ => g |x| * (exp (-(x^2)/(4*t)) / (2*√(π*t)))
  have h : (∫ x in Iic (0:ℝ), H x) = (∫ x in Ioi (0:ℝ), H x) := by
    have e := integral_comp_neg_Ioi 0 H
    simp only [H, abs_neg, neg_sq, neg_zero] at e
    exact e.symm
  change Integrable H at hi
  change (∫ x, H x) = _
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, h, ← two_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [H, abs_of_pos (mem_Ioi.mp hx)]
  ring

#print axioms folded

/-- Closed scalar form of a half-order relaxation mode. -/
noncomputable def mode (a c t : ℝ) : ℝ :=
  c * exp (a^2*t) * (1 - 2/√π * ∫ x in (0:ℝ)..a*√t, exp (-(x^2)))

/-- Translate the positive Gaussian tail using indicators. -/
theorem shifted_tail (k : ℝ) (hk : 0 ≤ k) :
    (∫ x in Ioi (0:ℝ), exp (-((x+k)^2))) =
      √π / 2 - ∫ x in (0:ℝ)..k, exp (-(x^2)) := by
  let G := fun x : ℝ => exp (-(x^2))
  have hG : Integrable G := by
    simpa [G] using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
  have h0 : (∫ x in Ioi (0:ℝ), G x) = √π/2 := by
    simpa [G] using integral_gaussian_Ioi 1
  have h : (∫ x in Ioi (0:ℝ), G (x+k)) = ∫ x in Ioi k, G x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (Ioi k |>.indicator G) k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (Ioi 0).indicator (fun y => G (y+k)) x = (Ioi k).indicator G (x+k)
    by_cases h : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem
        (mem_Ioi.mpr (show k < x+k by linarith))]
    · rw [indicator_of_notMem (show x ∉ Ioi 0 from h), indicator_of_notMem
        (show x+k ∉ Ioi k by rw [mem_Ioi]; linarith)]
  change (∫ x in Ioi (0:ℝ), G (x+k)) = √π/2 - ∫ x in (0:ℝ)..k, G x
  have hdis : Disjoint (Ioc 0 k) (Ioi k) :=
    Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy
  rw [h, intervalIntegral.integral_of_le hk, eq_sub_iff_add_eq, add_comm, ← h0,
    ← setIntegral_union hdis measurableSet_Ioi hG.integrableOn hG.integrableOn]
  have hu : Ioc 0 k ∪ Ioi k = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h'|h')
      · exact h'.1
      · exact hk.trans_lt h'
    · exact fun hx => or_iff_not_imp_right.mpr fun h' => ⟨hx, le_of_not_gt h'⟩
  rw [hu]

/-- The solution obtained by mixing a heat eigenmode with the
folded Gaussian has the closed scalar form used below. -/
theorem mixture {a t : ℝ} (c : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), (c * exp (-a*x)) *
      (exp (-(x^2)/(4*t)) / √(π*t))) = mode a c t := by
  let k := a*√t
  let b := (2*√t)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hp := Real.sqrt_pos.mpr ht
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have point (x : ℝ) : (c * exp (-a*x)) * (exp (-(x^2)/(4*t)) / √(π*t)) =
      (c*exp (a^2*t)/√(π*t)) * exp (-((b*x+k)^2)) := by
    have e : -a*x + -(x^2)/(4*t) = a^2*t + -((b*x+k)^2) := by
      unfold b k
      field_simp
      rw [sq_sqrt ht.le]
      ring
    rw [show (c * exp (-a*x)) * (exp (-(x^2)/(4*t)) / √(π*t)) =
      c * (exp (-a*x)*exp (-(x^2)/(4*t))) / √(π*t) by ring, ← exp_add, e, exp_add]
    ring
  simp_rw [point]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => exp (-((x+k)^2))) 0 hb,
    mul_zero, smul_eq_mul, shifted_tail k (mul_nonneg ha hp.le)]
  unfold mode b k
  rw [inv_inv, Real.sqrt_mul Real.pi_pos.le]
  field_simp

#print axioms mixture

-- claim: H4-t4-4@1
/-- Solve the scalar initial-value equation in (4.14) for an
eigenfunction with L-eigenvalue −a and coefficient c. The singular
forcing is retained for all t > 0. Passing to a full spatial
series and verifying the domain and boundary conditions remain
separate. -/
theorem evolution (a c : ℝ) {t : ℝ} (ht : 0 < t) :
    mode a c 0 = c ∧
    HasDerivAt (mode a c) (-a*c/√(π*t) + a^2 * mode a c t) t := by
  refine ⟨by simp [mode], ?_⟩
  let F := fun x : ℝ => exp (-(x^2))
  have hf : Continuous F := by unfold F; fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 (a*√t)) hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt
  have h := hi.comp t ((Real.hasDerivAt_sqrt ht.ne').const_mul a)
  have he := ((((hasDerivAt_id' t).const_mul (a^2)).exp).const_mul c).mul
    ((h.const_mul (2/√π)).const_sub 1)
  have eq : exp (a^2*t) * F (a*√t) = 1 := by
    unfold F
    rw [← exp_add, mul_pow, sq_sqrt ht.le, add_neg_cancel, exp_zero]
  have p := Real.sqrt_pos.mpr pi_pos
  have q := Real.sqrt_pos.mpr ht
  convert he using 1
  · rfl
  · unfold mode
    rw [Real.sqrt_mul pi_pos.le]
    simp only [Function.comp_def, mul_one]
    field_simp
    linarith [congrArg (fun x : ℝ => a*c*x) eq]

#print axioms evolution

end NonLocalLib.Application.H4Brownian

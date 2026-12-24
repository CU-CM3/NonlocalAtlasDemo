module

public import NonLocalLib.Application.F8RoundTwo
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F8 · Radial cost of a transition layer

An L² translation bound of order r²/ε for r ≤ ε, r for ε ≤ r ≤ 1,
and one for r ≥ 1 yields exactly the three normalizations of Theorem 1.6.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F8Radial
open MeasureTheory Set Metric NonLocalLib.Application.F8
open scoped ENNReal Interval

variable {s ε : ℝ}

def variation (ε t : ℝ) := if t ≤ ε then t^2 / ε else if t ≤ 1 then t else 1

def integrand (s ε t : ℝ) := if t ≤ ε then t^(1-2*s) / ε else
  if t ≤ 1 then t^(-2*s) else t^(-1-2*s)

def middle (s ε : ℝ) :=
  if s = 1/2 then -Real.log ε else (1-ε^(1-2*s)) / (1-2*s)

def primitive (s ε : ℝ) :=
  ε^(1-2*s) / (2-2*s) + middle s ε + 1 / (2*s)

private theorem cost (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε) (hε' : ε ≤ 1) :
    IntegrableOn (integrand s ε) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), integrand s ε t) = primitive s ε := by
  have h₁ : -1 < 1-2*s := by linarith
  have h₂ : (0:ℝ) ∉ [[ε,1]] := by rw [uIcc_of_le hε']; simp [hε.not_ge]
  have h₃ : -1-2*s < -1 := by linarith
  have e₁ : EqOn (integrand s ε) (fun t => t^(1-2*s) / ε) (Ioc 0 ε) := by
    intro t ht
    simp [integrand, ht.2]
  have e₂ : EqOn (integrand s ε) (fun t => t^(-2*s)) (Ioc ε 1) := by
    intro t ht
    simp [integrand, ht.1.not_ge, ht.2]
  have e₃ : EqOn (integrand s ε) (fun t => t^(-1-2*s)) (Ioi 1) := by
    intro t ht
    have h : 1 < t := ht
    simp [integrand, (hε'.trans_lt h).not_ge, h.not_ge]
  have i₁ : IntegrableOn (integrand s ε) (Ioc 0 ε) := by
    rw [integrableOn_congr_fun e₁ measurableSet_Ioc]
    exact ((intervalIntegral.intervalIntegrable_rpow' h₁ (a := 0) (b := ε)).1).div_const _
  have i₂ : IntegrableOn (integrand s ε) (Ioc ε 1) := by
    rw [integrableOn_congr_fun e₂ measurableSet_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h₂)).1
  have i₃ : IntegrableOn (integrand s ε) (Ioi 1) := by
    rw [integrableOn_congr_fun e₃ measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt h₃ zero_lt_one
  have h12 : Ioc (0:ℝ) ε ∪ Ioc ε 1 = Ioc 0 1 := Ioc_union_Ioc_eq_Ioc hε.le hε'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, ← h12]
  refine ⟨(i₁.union i₂).union i₃, ?_⟩
  rw [setIntegral_union (by rw [h12]; exact Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (i₁.union i₂) i₃, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i₁ i₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioc e₂,
    setIntegral_congr_fun measurableSet_Ioi e₃, integral_Ioi_rpow_of_lt h₃ zero_lt_one,
    integral_div, ← intervalIntegral.integral_of_le hε.le, ← intervalIntegral.integral_of_le hε',
    integral_rpow (Or.inl h₁), show 1-2*s+1 = 2-2*s by ring,
    Real.zero_rpow (by linarith : 2-2*s ≠ 0), sub_zero, Real.one_rpow]
  unfold primitive middle
  congr 1
  · congr 1
    · rw [show 2-2*s = 1-2*s+1 by ring, Real.rpow_add_one hε.ne']
      field_simp
    split
    · subst s
      simp_rw [show (-2:ℝ)*(1/2) = -1 by norm_num, Real.rpow_neg_one, ← one_div]
      rw [integral_one_div_of_pos hε zero_lt_one, one_div, Real.log_inv]
    next h =>
      rw [integral_rpow (Or.inr ⟨by intro heq; exact h (by linarith), h₂⟩), Real.one_rpow, show -2*s+1 = 1-2*s by ring]
  rw [show -1-2*s+1 = -(2*s) by ring, neg_div_neg_eq]

theorem normalization (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ε^(2*s) * primitive s ε ≤ C * renormalizer s ε ∧
      ε ≤ renormalizer s ε ∧ 0 < renormalizer s ε := by
  have h₀ : 0 < 2-2*s := by linarith
  have h₁ : 0 < 2*s := by positivity
  have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h₃ (x : ℝ) (hx : 0 < x) : x^(2*s)*x^(1-2*s) = x := by
    rw [← Real.rpow_add hx, show 2*s+(1-2*s) = 1 by ring, Real.rpow_one]
  rcases lt_trichotomy s (1/2) with h|h|h
  · have hd : 0 < 1-2*s := by linarith
    refine ⟨1/(2-2*s)+1/(1-2*s)+1/(2*s), by positivity, ?_⟩
    intro ε he he'
    have hp : ε^(1-2*s) ≤ 1 :=
      Real.rpow_le_one he.le (he'.trans h₂) hd.le
    rw [renormalizer, ite_eq_left h]
    refine ⟨?_, ?_, by positivity⟩
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold primitive middle
      rw [ite_eq_right h.ne]
      exact add_le_add (add_le_add (div_le_div_of_nonneg_right hp h₀.le)
        (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hd.le)) le_rfl
    exact (h₃ ε he).symm.trans_le (mul_le_of_le_one_right (by positivity) hp)
  · subst s
    refine ⟨3, by norm_num, ?_⟩
    intro ε he he'
    have hl : Real.log ε ≤ -1 := (Real.log_le_iff_le_exp he).mpr he'
    have hneg : ε * Real.log ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
    norm_num [primitive,middle,renormalizer,abs_of_nonpos hneg]
    constructor
    · nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hd : 0 < 2*s-1 := by linarith
  refine ⟨1/(2-2*s)+1/(2*s-1)+1/(2*s), by positivity, ?_⟩
  intro ε he he'
  have hp : ε^(2*s) ≤ ε := by
    calc
      _ ≤ ε^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge he (he'.trans h₂) (by linarith)
      _ = ε := Real.rpow_one _
  simp only [renormalizer, ite_eq_right h.not_gt, ite_eq_right h.ne', primitive, middle]
  refine ⟨?_,le_rfl,he⟩
  rw [show (1-ε^(1-2*s))/(1-2*s) = (ε^(1-2*s)-1)/(2*s-1) by
    rw [← neg_sub (ε^(1-2*s)) 1, ← neg_sub (2*s) 1, neg_div_neg_eq],
    mul_add, mul_add, add_mul, add_mul, ← mul_div_assoc, h₃ ε he, ← mul_div_assoc,
    mul_sub, h₃ ε he, mul_one, ← mul_div_assoc, mul_one]
  simp only [one_div,← div_eq_inv_mul]
  exact add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hd.le))
    (div_le_div_of_nonneg_right hp h₁.le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def polar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  (Module.finrank ℝ E : ℝ) * volume.real (ball (0:E) 1)

theorem integral_cost (hs : 0 < s) (hs' : s < 1) (he : 0 < ε) (he' : ε ≤ 1) :
    (∫⁻ x : E, ENNReal.ofReal (NonLocalLib.Kernel.Fractional.weight (2*s) x *
      variation ε ‖x‖)) = ENNReal.ofReal (polar E * primitive s ε) := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  let G (t : ℝ) := t^(-(n:ℝ)-2*s) * variation ε t
  have eq : EqOn (fun t : ℝ => t^(n-1) • G t) (integrand s ε) (Ioi 0) := by
    intro t ht
    have hp : 0 < t := ht
    simp only [smul_eq_mul, G, variation, integrand, ← mul_assoc, ← Real.rpow_natCast,
      Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hp, show (n:ℝ)-1+(-(n:ℝ)-2*s) =
        -1-2*s by ring]
    split
    · rw [← mul_div_assoc, ← Real.rpow_add hp]
      ring_nf
    split
    · rw [← Real.rpow_add_one hp.ne', show -1-2*s+1 = -2*s by ring]
    rw [mul_one]
  have h := cost hs hs' he he'
  have hi : Integrable (fun x : E => G ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume, integrableOn_congr_fun eq measurableSet_Ioi]
    exact h.1
  change (∫⁻ x : E, ENNReal.ofReal (G ‖x‖)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => ?_),
    integral_fun_norm_addHaar volume, setIntegral_congr_fun measurableSet_Ioi eq, h.2, polar,
    nsmul_eq_mul, smul_eq_mul, mul_assoc]
  change 0 ≤ G ‖x‖
  unfold G variation
  split_ifs <;> positivity

end NonLocalLib.Application.F8Radial

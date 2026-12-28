module

public import NonLocalLib.Application.E8FifthCeiling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# E8 · Integrating the self-similar clock

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
A step of size 2^(m−1) in physical time doubles the similarity
factor. This fixes the coefficients in both endpoint inequalities.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def exponent (m : ℝ) := (m-1)⁻¹
def step (m : ℝ) := (2:ℝ)^(m-1)
def v (m : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) := t^(exponent m)*u t x
def separated (m : ℝ) (S : X → ℝ) (t : ℝ) (x : X) := S x / t^(exponent m)

theorem exponent_pos (hm : 1 < m) : 0 < exponent m := inv_pos.mpr (sub_pos.mpr hm)
theorem step_gt (hm : 1 < m) : 1 < step m :=
  Real.one_lt_rpow (by norm_num) (sub_pos.mpr hm)

theorem step_lt (hm : 1 < m) (ht : 0 < t) : t < step m * t :=
  lt_mul_of_one_lt_left ht (step_gt hm)

theorem double (hm : 1 < m) (ht : 0 < t) :
    (step m * t)^(exponent m) = 2*t^(exponent m) := by
  unfold step exponent
  rw [Real.mul_rpow (by positivity) ht.le,Real.rpow_rpow_inv (by norm_num) (sub_pos.mpr hm).ne']

theorem clock_power (hm : 1 < m) (ht : 0 < t) (hx : 0 ≤ x) :
    (x/t^(exponent m))^m = x^m*t^(-exponent m - 1) := by
  have he : exponent m * m = exponent m + 1 := by
    have h := (sub_pos.mpr hm).ne'
    unfold exponent
    field_simp
    ring
  rw [Real.div_rpow hx (by positivity), ← Real.rpow_mul ht.le, he,
    show -exponent m - 1 = -(exponent m+1) by ring, Real.rpow_neg ht.le,div_eq_mul_inv]

theorem clock_int (hm : 1 < m) (ha : 0 < a) (b x : ℝ) :
    IntegrableOn (fun t : ℝ => (x/t^(exponent m))^m) (Icc a b) := by
  have hc : ContinuousOn (fun t : ℝ => (x/t^(exponent m))^m) (Icc a b) := by
    refine ContinuousOn.rpow_const (continuousOn_const.div
      (continuousOn_id.rpow_const ?_) ?_) ?_
    · intro t ht
      exact Or.inl (ha.trans_le ht.1).ne'
    · intro t ht
      exact (Real.rpow_pos_of_pos (ha.trans_le ht.1) _).ne'
    intro _ _
    exact Or.inr (zero_le_one.trans hm.le)
  exact hc.integrableOn_Icc

theorem clock_integral (hm : 1 < m) (ha : 0 < a) (hb : a < b) (hx : 0 ≤ x) :
    (∫ t in Icc a b, (x/t^(exponent m))^m) =
      (m-1)*x^m*((a^(exponent m))⁻¹-(b^(exponent m))⁻¹) := by
  have he := exponent_pos hm
  have hi : 0 ∉ uIcc a b := by
    rw [uIcc_of_le hb.le]
    exact fun h => not_le.mpr ha h.1
  have hg : (∫ t in Icc a b, (x/t^(exponent m))^m) =
      ∫ t in Icc a b, x^m*t^(-exponent m - 1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact clock_power hm (ha.trans_le ht.1) hx
  rw [hg,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inr ⟨by linarith only [he],hi⟩),
    sub_add_cancel,Real.rpow_neg (ha.trans hb).le,Real.rpow_neg ha.le]
  unfold exponent
  have h := (sub_pos.mpr hm).ne'
  field_simp
  ring

theorem step_integral (hm : 1 < m) (ht : 0 < t) (hx : 0 ≤ x) :
    (2*t^(exponent m))*(∫ τ in Icc t (step m * t), (x/τ^(exponent m))^m) = (m-1)*x^m := by
  rw [clock_integral hm ht (step_lt hm ht) hx,double hm ht]
  field_simp
  ring

#print axioms clock_integral
#print axioms step_integral

end NonLocalLib.Application.E8Fifth

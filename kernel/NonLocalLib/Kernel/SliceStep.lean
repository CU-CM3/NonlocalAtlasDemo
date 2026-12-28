module

public import NonLocalLib.Kernel.SlicePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A point mass is the derivative of a step with the same amplitude -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

def stepAt (t a : ℝ) := (Ioi t).indicator (fun _ => a)

theorem stepAt_integrable (t a A B : ℝ) : IntegrableOn (stepAt t a) (Ioo A B) :=
  (integrableOn_const (μ := volume) measure_Ioo_lt_top.ne).indicator measurableSet_Ioi

theorem stepAt_value (t a x : ℝ) :
    stepAt t a x = if t < x then a else 0 := by simp [stepAt,Set.indicator,Set.mem_Ioi]

theorem stepAt_test (q : Test D) (ht : t ∈ Ioo A B) (hr : q.φ B = 0) (a : ℝ) :
    (∫ x in Ioo A B, stepAt t a x*q.d x) = -(a*q.φ t) := by
  have he : (fun x => stepAt t a x*q.d x) = (Ioi t).indicator (fun x => a*q.d x) := by
    ext x
    by_cases hx : t < x <;> simp [stepAt_value,Set.indicator,Set.mem_Ioi,hx]
  have hi : Ioo A B ∩ Ioi t = Ioo t B := by
    ext x
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨ht.1.trans hx.1,hx.2⟩,hx.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ioi,hi,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => q.deriv x)
      (q.continuous.intervalIntegrable _ _),hr,zero_sub,mul_neg]

theorem primitive_integrable (g : ScalarField) (hab : A < B) :
    IntegrableOn (primitive g A) (Ioo A B) := by
  have h := (primitive_ac g A B).continuousOn
  rw [uIcc_of_le hab.le] at h
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem primitive_test_open (g : ScalarField) (q : Test D) (hab : A < B)
    (hl : q.φ A = 0) (hr : q.φ B = 0) :
    (∫ x in Ioo A B, primitive g A x*q.d x) = -(∫ x in Ioo A B, g x*q.φ x) := by
  simpa only [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
    using primitive_test g q hl hr

#print axioms stepAt_integrable
#print axioms stepAt_value
#print axioms stepAt_test
#print axioms primitive_integrable
#print axioms primitive_test_open
end NonLocalLib.Kernel.SliceLimit

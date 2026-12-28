module

public import NonLocalLib.Kernel.SliceGriffith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Testing by a compact primitive and integration by parts for the bulk density -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

theorem Test.regular (q : Test D) : ContDiff ℝ 1 q.φ :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (q.deriv x).differentiableAt,
    (funext fun x => (q.deriv x).deriv : _root_.deriv q.φ = q.d).symm ▸ q.continuous⟩

theorem compact_primitive (h : Icc A B ⊆ D) (hv : Continuous v)
    (hz : ∀ x ∉ Ioo A B, v x = 0) (hm : (∫ x in A..B, v x) = 0) :
    ∃ q : Test D, q.d = v ∧ ∀ x ∉ Ioo A B, q.φ x = 0 := by
  let p (x : ℝ) := ∫ t in A..x, v t
  have hd (x : ℝ) : HasDerivAt p (v x) x :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have h₀ (x : ℝ) (hx : x ∉ Ioo A B) : p x = 0 := by
    unfold p
    rcases not_and_or.mp hx with hl|hr
    · refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_ge (not_lt.mp hl)]
      exact fun y hy => hz y fun hy' => hy.2.not_gt hy'.1
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable A B)
        (hv.intervalIntegrable B x),hm,zero_add]
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (not_lt.mp hr)]
      exact fun y hy => hz y fun hy' => hy.1.not_gt hy'.2
  have hs : tsupport p ⊆ Icc A B :=
    closure_minimal (fun x hx => Ioo_subset_Icc_self (by_contra fun hn => hx (h₀ x hn)))
      isClosed_Icc
  exact ⟨⟨p,v,hd,hv,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h⟩,rfl,h₀⟩

def primitive (g : ScalarField) (a x : ℝ) := ∫ y in a..x, g y

theorem density_interval (g : ScalarField) (A B : ℝ) : IntervalIntegrable (⇑g) volume A B :=
  intervalIntegrable_iff.mpr (((Lp.memLp g).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc |>.mono_set uIoc_subset_uIcc)

theorem primitive_ac (g : ScalarField) (A B : ℝ) :
    AbsolutelyContinuousOnInterval (primitive g A) A B :=
  (density_interval g A B).absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem primitive_test (g : ScalarField) (q : Test D)
    (hl : q.φ A = 0) (hr : q.φ B = 0) :
    (∫ x in A..B, primitive g A x*q.d x) = -(∫ x in A..B, g x*q.φ x) := by
  have hac := primitive_ac g A B
  have h := hac.integral_mul_deriv_eq_deriv_mul
    (q.regular.contDiffOn.absolutelyContinuousOnInterval)
  simp only [hl,hr,mul_zero,sub_zero,zero_sub,(q.deriv _).deriv] at h
  refine h.trans (congrArg Neg.neg ?_)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (f := fun y => g y) (density_interval g A B)] with x hx hy
  exact congrArg (· * q.φ x) (hx (uIoc_subset_uIcc hy) A (by simp)).deriv

#print axioms Test.regular
#print axioms compact_primitive
#print axioms density_interval
#print axioms primitive_ac
#print axioms primitive_test
end NonLocalLib.Kernel.SliceLimit

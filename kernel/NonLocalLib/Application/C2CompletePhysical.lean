module

public import NonLocalLib.Application.C2CompleteRows
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Ordinary and principal-value interpretations of (5.10)

Du, Gunzburger, Lehoucq and Zhou (7 September 2011), PDF
pp. 26–29. The second moment gives absolute convergence of
(5.10b) almost everywhere. We give (5.10a) its symmetric
punctured-ball interpretation and prove that it agrees with
the ordinary integral wherever that integral exists. In
particular (5.13c) with s = 0 suffices for the ordinary row.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

open NonLocalLib.Kernel.Fractional (exclude exclude_limit)

variable {n : ℕ} {k φ : ℝ → ℝ} {ε : ℝ}

theorem removed_weight (K : SecondMoment n k) (i : Fin n) {r : ℝ} (hr : 0 < r) :
    Integrable (exclude r (oddWeight k (frame n i))) := by
  apply (K.finite.div_const r).mono'
    ((odd_measurable K i).aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const measurable_norm))
  filter_upwards with z
  have hp := K.nonneg _ (norm_nonneg z)
  change ‖exclude r (oddWeight k (frame n i)) z‖ ≤ _
  unfold exclude
  split
  next hz =>
    refine (odd_bound K i z).trans ((le_div_iff₀ hr).mpr ?_)
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)) hp
  next => rw [norm_zero]; positivity

/-- Odd terms integrate to zero on every symmetric annulus. -/
theorem punctured_eq (K : SecondMoment n k) (i : Fin n) {x : R n} {f : R n → ℂ}
    (he : Integrable (fun z => edge k (frame n i) f z x)) {r : ℝ} (hr : 0 < r) :
    Integrable (exclude r (plus k (frame n i) f x)) ∧
    (∫ z, exclude r (plus k (frame n i) f x) z) =
      ∫ z, exclude r (fun y => edge k (frame n i) f y x) z := by
  let q := exclude r (oddWeight k (frame n i))
  have hz : (∫ z, q z) = 0 := by
    have h : ∀ z, q (-z) = -q z := by
      intro z
      simp only [q, exclude, norm_neg, oddWeight, inner_neg_right]
      split <;> simp
    have e := integral_neg_eq_self q volume
    simp_rw [h, integral_neg] at e
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [two_mul, mul_zero]
    exact neg_eq_iff_add_eq_zero.mp e
  have ha : Integrable (exclude r (fun z => edge k (frame n i) f z x)) :=
    he.indicator (measurableSet_lt measurable_const measurable_norm)
  have hb : Integrable q := removed_weight K i hr
  have hs : exclude r (plus k (frame n i) f x) =
      fun z => exclude r (fun y => edge k (frame n i) f y x) z + q z * (2*f x) := by
    funext z
    unfold q exclude plus edge Increment.diff
    split <;> ring
  rw [hs]
  refine ⟨ha.add (hb.mul_const _), ?_⟩
  rw [integral_add ha (hb.mul_const (2*f x)), integral_mul_const, hz, zero_mul, add_zero]

def sumRow (φ : ℝ → ℝ) (i : Fin n) (f : R n → ℂ) (x z : R n) :=
  ((φ ‖z‖ * z i : ℝ) : ℂ) * (f (x+z) + f x)

def diffRow (φ : ℝ → ℝ) (i : Fin n) (f : R n → ℂ) (x z : R n) :=
  ((φ ‖z‖ * z i : ℝ) : ℂ) * (f (x+z) - f x)

theorem cut_sum (ε : ℝ) (φ : ℝ → ℝ) (i : Fin n) (f : R n → ℂ) (x : R n) :
    plus (restrictProfile ε φ) (frame n i) f x =
      (ball 0 ε).indicator (sumRow φ i f x) := by
  funext z
  simp only [plus, oddWeight, frame, EuclideanSpace.basisFun_inner, restrictProfile,
    Set.indicator, mem_ball, dist_zero_right, sumRow]
  split <;> simp

theorem cut_diff (ε : ℝ) (φ : ℝ → ℝ) (i : Fin n) (f : R n → ℂ) (x : R n) :
    (fun z => edge (restrictProfile ε φ) (frame n i) f z x) =
      (ball 0 ε).indicator (diffRow φ i f x) := by
  funext z
  simp only [edge, Increment.diff, oddWeight, frame, EuclideanSpace.basisFun_inner,
    restrictProfile, Set.indicator, mem_ball, dist_zero_right, diffRow]
  split <;> simp

/-- A principal value here includes absolute integrability at
every positive truncation radius, even before taking the limit. -/
structure PrincipalRow (ε : ℝ) (f : R n → ℂ) (a : ℂ) : Prop where
  finite : ∀ r > 0, IntegrableOn (exclude r f) (ball 0 ε)
  value : Tendsto (fun r => ∫ z in ball 0 ε, exclude r f z) (𝓝[>] 0) (𝓝 a)

theorem PrincipalRow.ordinary {f : R n → ℂ} {a : ℂ} (h : PrincipalRow ε f a)
    (hi : IntegrableOn f (ball 0 ε)) (h0 : f 0 = 0) : (∫ z in ball 0 ε, f z) = a := by
  have hs := exclude_limit (hi.integrable_indicator measurableSet_ball)
    (by simp [Set.indicator, h0])
  rw [integral_indicator measurableSet_ball] at hs
  refine tendsto_nhds_unique (hs.congr ?_) h.value
  intro r
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext z
  unfold exclude Set.indicator
  split_ifs <;> simp_all only [ite_true, ite_false]

/-- Formula (5.10) in the H¹-to-L² realization, with the
ordinary integral for the difference row, and the principal
value for the sum row. Both are evaluated on the same
representative of the input. -/
theorem integral_rows (P : Normalized n ε φ) (i : Fin n) (u : H n 1) :
    ∀ᵐ x, PrincipalRow ε (sumRow φ i (physicalInput n u) x)
        (forward (restrictProfile ε φ) i u x) ∧
      IntegrableOn (diffRow φ i (physicalInput n u) x) (ball 0 ε) ∧
      -(∫ z in ball 0 ε, diffRow φ i (physicalInput n u) x z) =
        -(forward (restrictProfile ε φ) i u x) := by
  have K := P.second (Fin.pos i)
  let f := physicalInput n u
  filter_upwards [centered_rows K i u] with x hx
  obtain ⟨hi, he⟩ := hx
  have hp (r : ℝ) (hr : 0 < r) := punctured_eq K i hi hr
  have ha := exclude_limit hi (by simp [edge, Increment.diff])
  rw [he] at ha
  have hc (r : ℝ) : exclude r (plus (restrictProfile ε φ) (frame n i) f x) =
      (ball 0 ε).indicator (exclude r (sumRow φ i f x)) := by
    rw [cut_sum]
    funext z
    unfold exclude Set.indicator
    split_ifs <;> simp_all only [ite_true, ite_false]
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_, ?_⟩
  · have h := (hp r hr).1
    rw [hc, integrable_indicator_iff measurableSet_ball] at h
    exact h
  · refine ha.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← (hp r hr).2, hc, integral_indicator measurableSet_ball]
  · rw [cut_diff, integrable_indicator_iff measurableSet_ball] at hi
    exact hi
  · rw [cut_diff, integral_indicator measurableSet_ball] at he
    exact congrArg Neg.neg he

theorem ordinary_rows (P : Normalized n ε φ) (i : Fin n) (u : H n 1)
    (hm : IntegrableOn (fun z : R n => φ ‖z‖ * ‖z‖) (ball 0 ε)) :
    ∀ᵐ x, IntegrableOn (sumRow φ i (physicalInput n u) x) (ball 0 ε) ∧
      (∫ z in ball 0 ε, sumRow φ i (physicalInput n u) x z) =
        forward (restrictProfile ε φ) i u x := by
  let k := restrictProfile ε φ
  let f := physicalInput n u
  have K := P.second (Fin.pos i)
  have hi : Integrable (fun z : R n => k ‖z‖ * ‖z‖) := by
    unfold k
    rw [cut_integrand ε φ (fun z : R n => ‖z‖)]
    exact hm.integrable_indicator measurableSet_ball
  have hw : Integrable (oddWeight k (frame n i)) :=
    hi.mono' (odd_measurable K i).aestronglyMeasurable (Eventually.of_forall (odd_bound K i))
  filter_upwards [integral_rows P i u, centered_rows K i u] with x hx h
  have hs : plus k (frame n i) f x =
      fun z => edge k (frame n i) f z x + oddWeight k (frame n i) z * (2 * f x) := by
    funext z
    unfold plus edge Increment.diff
    ring
  have ha : Integrable (plus k (frame n i) f x) := by
    rw [hs]
    exact h.1.add (hw.mul_const _)
  unfold k at ha
  rw [cut_sum, integrable_indicator_iff measurableSet_ball] at ha
  exact ⟨ha, hx.1.ordinary ha (by simp [sumRow])⟩

#print axioms integral_rows
#print axioms ordinary_rows

end NonLocalLib.Application.C2Complete.Sobolev

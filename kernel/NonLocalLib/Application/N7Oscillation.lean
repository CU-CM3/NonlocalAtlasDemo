module

public import NonLocalLib.Application.N7Cells
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N7 · One-dimensional H² interpolation on a single cell

Write the first derivative in its absolutely continuous representative.
The second derivative is square integrable, with no pointwise bound.
All integrals in this file are in local coordinates on [0,b].
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory Filter

variable {b x y : ℝ} {f d w : ℝ → ℝ}

structure Regular (b : ℝ) (f d w : ℝ → ℝ) : Prop where
  pos : 0 < b
  cont : ContinuousOn f (Icc 0 b)
  deriv : ∀ t ∈ Ioo 0 b, HasDerivAt f (d t) t
  dc : ContinuousOn d (Icc 0 b)
  first : IntervalIntegrable w volume 0 b
  second : IntervalIntegrable (fun t => w t ^ 2) volume 0 b
  law : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, d y - d x = ∫ t in x..y, w t

def size (w : ℝ → ℝ) (b : ℝ) := ∫ t in (0:ℝ)..b, w t ^ 2
def angle (f : ℝ → ℝ) (b : ℝ) := (f b - f 0) / b
def segment (f : ℝ → ℝ) (b t : ℝ) := angle f b * t + f 0

lemma size_pos (w : ℝ → ℝ) (hb : 0 ≤ b) : 0 ≤ size w b :=
  intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _

lemma variance (hxy : x ≤ y) (i : IntervalIntegrable w volume x y)
    (j : IntervalIntegrable (fun t => w t ^ 2) volume x y) :
    (∫ t in x..y, w t)^2 ≤ (y-x) * ∫ t in x..y, w t ^ 2 := by
  rcases hxy.eq_or_lt with rfl|lt
  · simp
  let m := ∫ t in x..y, w t
  let L := y-x
  have pos : 0 < L := sub_pos.mpr lt
  have h (t) (_ : t ∈ Icc x y) :
      2*L*m*w t ≤ L^2*w t^2 + m^2 := by linarith only [sq_nonneg (L*w t-m)]
  have z := intervalIntegral.integral_mono_on lt.le (i.const_mul (2*L*m))
    ((j.const_mul (L^2)).add intervalIntegrable_const) h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (j.const_mul (L^2)) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at z
  change 2*L*m*m ≤ L^2*(∫ t in x..y, w t ^ 2) + L*m^2 at z
  apply le_of_mul_le_mul_left _ pos
  change L*m^2 ≤ L*(L*(∫ t in x..y, w t ^ 2))
  linarith only [z]

lemma osc_le (a : Regular b f d w) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (h : x ≤ y) :
    (d y-d x)^2 ≤ b * size w b := by
  rw [a.law x hx y hy]
  have get (v : ℝ → ℝ) (hi : IntervalIntegrable v volume 0 b) :
      IntervalIntegrable v volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hi.1.mono_set (Ioc_subset_Ioc hx.1 hy.2))
  have u := variance h (get _ a.first) (get _ a.second)
  have k := intervalIntegral.integral_mono_interval hx.1 h hy.2
    (Eventually.of_forall fun t => sq_nonneg (w t)) a.second
  have n : 0 ≤ ∫ t in x..y, w t ^ 2 :=
    intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _
  exact u.trans (mul_le_mul (by linarith [hx.1,hy.2]) k n a.pos.le)

lemma angle_error (a : Regular b f d w) (hx : x ∈ Icc 0 b) :
    (d x-angle f b)^2 ≤ b * size w b := by
  obtain ⟨t,ht,z⟩ := exists_hasDerivAt_eq_slope f d a.pos a.cont a.deriv
  rw [sub_zero] at z
  rw [angle,← z]
  have m : t ∈ Icc 0 b := ⟨ht.1.le,ht.2.le⟩
  rcases le_total t x with h|h
  · exact osc_le a m hx h
  rw [← neg_sq,neg_sub]
  exact osc_le a hx m h

lemma value_error (a : Regular b f d w) (hx : x ∈ Icc 0 b) :
    (f x-segment f b x)^2 ≤ b^3 * size w b := by
  have hb := a.pos
  rcases hx.1.eq_or_lt with e|p
  · rw [← e,segment,mul_zero,zero_add,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (size_pos _ hb.le)
  have sub : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc_right hx.2
  obtain ⟨y,hy,z⟩ := exists_hasDerivAt_eq_slope f d p (a.cont.mono sub)
    (fun t ht => a.deriv t ⟨ht.1,ht.2.trans_le hx.2⟩)
  rw [sub_zero] at z
  have key : f x-segment f b x = x * (d y-angle f b) := by
    unfold segment
    linarith only [(eq_div_iff p.ne').mp z]
  rw [key,mul_pow]
  have m : y ∈ Icc 0 b := sub ⟨hy.1.le,hy.2.le⟩
  apply (mul_le_mul (pow_le_pow_left₀ p.le hx.2 2) (angle_error a m)
    (sq_nonneg _) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

end NonLocalLib.Application.N7.Aligned

module

public import NonLocalLib.Kernel.HalfTaylor
public import NonLocalLib.Kernel.HalfCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A boundary-layer expansion for the mixed problem

We work from the physical rows of (25) and the reflected load with
its negative half factor. For s > x only the positive displacement
is in the body. The positive-displacement measure is twice the
radial density. The polynomial below uses that measure.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NonLocalLib.Kernel.HalfRow
open scoped NNReal

namespace NonLocalLib.Application.N3.Layer

variable {u v f g : ℝ → ℝ} {A x s δ : ℝ}

def tail (u f g : ℝ → ℝ) (z : ℝ) :=
  remainder u (f 0) z + g 0 * z^3 / 6

def drift (f g : ℝ → ℝ) (z : ℝ) := f z - f 0 - g 0 * z

/-- On the missing half of the row, relative to 2ρ(s) ds. -/
def poly (x s : ℝ) := if s ≤ x then 0 else 5*s^3/12 - x*s^2 + x^2*s/2

theorem tailBound (r : ClassicalData A u v f g) (hA : 0 ≤ A) (hs : s ∈ Icc 0 2) :
    |tail u f g s| ≤ A*s^4 := by
  have sub : Icc 0 s ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc le_rfl hs.2
  rw [show A*s^4 = (A*s)*s^3 by ring]
  refine cubic (tail u f g) (fun t => v t + f 0*t + g 0*t^2/2)
    (fun t => -f t + f 0 + g 0*t) (fun t => -g t + g 0) hs.1
    (mul_nonneg hA hs.1) (by simp [tail,remainder]) (by simp [r.neumann])
    (by simp) ?_ ?_ ?_ ?_
  · intro t ht
    convert (((r.du t (sub ht)).sub_const (u 0)).fun_add
      ((((hasDerivAt_id' t).pow 2).const_mul (f 0)).div_const 2)).fun_add
      ((((hasDerivAt_id' t).pow 3).const_mul (g 0)).div_const 6) using 1
    · funext y
      simp [tail,remainder,div_eq_mul_inv]
    · norm_num
      ring
  · intro t ht
    convert ((r.dv t (sub ht)).fun_add ((hasDerivAt_id' t).const_mul (f 0))).fun_add
      ((((hasDerivAt_id' t).pow 2).const_mul (g 0)).div_const 2) using 1
    norm_num
    ring
  · intro t ht
    convert ((r.df t (sub ht)).neg.add_const (f 0)).fun_add
      ((hasDerivAt_id' t).const_mul (g 0)) using 1
    simp
  · intro t ht
    rw [neg_add_eq_sub]
    have m := r.modulus 0 ⟨le_rfl,by norm_num⟩ _ (sub ht)
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at m
    exact m.trans (mul_le_mul_of_nonneg_left ht.2 hA)

#print axioms tailBound

theorem driftBound (r : ClassicalData A u v f g) (hA : 0 ≤ A) (hs : s ∈ Icc 0 2) :
    |drift f g s| ≤ A*s^2 := by
  have sub : Icc 0 s ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc le_rfl hs.2
  have h := first (F := drift f g) (G := fun t => g t - g 0) (B := A*s) hs.1
    (fun t ht => by
      change HasDerivAt (fun y => f y - f 0 - g 0 * y) _ _
      simpa only [mul_one] using
        ((r.df t (sub ht)).sub_const (f 0)).fun_sub ((hasDerivAt_id' t).const_mul (g 0)))
    (fun t ht => by
      have m := r.modulus t (sub ht) 0 ⟨le_rfl,by norm_num⟩
      rw [sub_zero, abs_of_nonneg ht.1] at m
      exact m.trans (mul_le_mul_of_nonneg_left ht.2 hA))
  rw [show drift f g 0 = 0 by simp [drift],sub_zero] at h
  exact h.trans_eq (by ring)

#print axioms driftBound

theorem localBound (r : ClassicalData A u v f g) (hA : 0 ≤ A)
    (hx : x ∈ Ico 0 1) (hs : s ∈ Icc 0 1) :
    |defect u f x s - g 0 * poly x s| ≤ 19*A*s^4 := by
  have sx := hx.1
  have ss := hs.1
  rcases le_or_gt s x with h|h
  · have e : defect u f x s - g 0 * poly x s = 2*u x-u (x+s)-u (x-s)-s^2*f x := by
      simp only [defect, jump, correction, poly, ite_eq_left h]
      ring
    rw [e]
    exact (r.centered hA hx ss h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hmain : defect u f x s - g 0 * poly x s =
      tail u f g x - tail u f g (x+s) +
      ((s-x)^2-x^2)*(drift f g x + drift f g (s-x))/4 - s^2*drift f g x := by
    rw [decompose _ _ h]
    simp only [poly,ite_eq_right h.not_ge,tail,drift]
    ring
  have py : 0 ≤ s-x := (sub_pos.mpr h).le
  have sy : s-x ≤ s := sub_le_self _ sx
  have ax : x ∈ Icc (0:ℝ) 2 := ⟨sx,by linarith [hx.2]⟩
  have tx := (tailBound r hA ax).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sx h.le 4) hA)
  have ts := (tailBound r hA (s := x+s) ⟨by positivity, by linarith [hx.2,hs.2]⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show x+s ≤ 2*s by linarith) 4) hA)
  have dx := (driftBound r hA ax).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sx h.le 2) hA)
  have dy := (driftBound r hA (s := s-x) ⟨py,by linarith [hs.2]⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ py sy 2) hA)
  have a : |(s-x)^2-x^2| ≤ s^2 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ py sy 2),
      (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ sx h.le 2)⟩
  have mix : |((s-x)^2-x^2)*(drift f g x + drift f g (s-x))/4| ≤
      s^2 * (A*s^2+A*s^2) / 4 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul a ((abs_add_le _ _).trans (add_le_add dx dy)) (abs_nonneg _) (sq_nonneg _))
      (by norm_num)
  have last : |s^2*drift f g x| ≤ s^2*(A*s^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left dx (sq_nonneg _)
  rw [hmain]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add tx ts)) mix)) last).trans ?_)
  linarith only [show 0 ≤ A*s^4 by positivity]

#print axioms localBound

variable {k : ℝ → ℝ≥0}

theorem polynomialIntegrable (p : Horizon (increments k) δ)
    (hδ : δ ≤ 1) (hx : 0 ≤ x) : Integrable (poly x) (increments k) := by
  refine (p.finite.const_mul 3).mono' ?_ ?_
  · have h : Measurable (poly x) := by
      unfold poly
      exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)
    exact h.aestronglyMeasurable
  · filter_upwards [p.range] with s hs
    rw [Real.norm_eq_abs]
    have ps := hs.1
    have ub := hs.2.trans hδ
    unfold poly
    split
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · rename_i ht
      have he := le_of_not_ge ht
      have a := mul_le_mul_of_nonneg_right he (sq_nonneg s)
      have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) ps
      have c := mul_le_mul_of_nonneg_right ub (sq_nonneg s)
      exact abs_le.mpr ⟨by nlinarith [show 0 ≤ x^2*s by positivity,show 0 ≤ s^3 by positivity],
        by nlinarith [show 0 ≤ x*s^2 by positivity]⟩

#print axioms polynomialIntegrable

/-- Translate the two physical spatial rows into a single paired defect. -/
theorem physical (p : Radial k δ) (hx : x ∈ Ico 0 1)
    (i : Integrable (spatial δ k u x)) (j : Integrable (reflected δ k f x)) :
    Integrable (defect u f x) (increments k) ∧
    (∫ s, defect u f x s ∂increments k) =
      (∫ y, spatial δ k u x y) + (∫ y, reflected δ k f x y) - f x := by
  have q := p.transfer (g := fun s => jump u x s + correction f x s)
    (F := fun s => spatial δ k u x (x+s) + spatial δ k u x (x-s) + reflected δ k f x (s-x))
    (((i.comp_add_left x).add (i.comp_sub_left x)).add
      (j.comp_sub_right x)).integrableOn (fun _ hs => coordinates p u f hx hs)
  have b := p.horizon.finite.mul_const (f x)
  refine ⟨q.1.sub b,?_⟩
  have main : IntegrableOn (fun s => spatial δ k u x (x+s) + spatial δ k u x (x-s))
      (Ioi 0) := ((i.comp_add_left x).add (i.comp_sub_left x)).integrableOn
  unfold defect
  rw [integral_sub q.1 b,q.2,integral_add main (j.comp_sub_right x).integrableOn,
    halves i x,reflect_integral hx.1,integral_mul_const,p.horizon.unit,one_mul]

#print axioms physical

-- claim: N3-l3-8@2
/-- Atlas revision of Lemma 3.8, with an explicit boundary polynomial
and a common second-order remainder. In the positive-displacement
measure 2ρ(s) ds the coefficient multiplies −g(0) = u'''(0).
It vanishes in the interior. The hypotheses specify a classical
extension and integrability of the two physical rows of (25). -/
theorem uniformExpansion (r : ClassicalData A u v f g) (hA : 0 ≤ A)
    (hd : δ ∈ Ioc (0:ℝ) 1) (p : Radial k δ) (hx : x ∈ Ico 0 1)
    (i : Integrable (spatial δ k u x)) (j : Integrable (reflected δ k f x)) :
    let T := f x - (∫ y, reflected δ k f x y) - (∫ y, spatial δ k u x y)
    let P := ∫ s, poly x s ∂increments k
    |T - (-g 0)*P| ≤ 19*A*δ^2 ∧ (δ ≤ x → P = 0) := by
  obtain ⟨hi,e⟩ := physical p hx i j
  have hp := polynomialIntegrable p.horizon hd.2 hx.1
  constructor
  · have bound : |∫ s, defect u f x s - g 0*poly x s ∂increments k| ≤ 19*A*δ^2 := by
      rw [← Real.norm_eq_abs]
      have z := p.horizon.finite.const_mul (19*A*δ^2)
      refine (norm_integral_le_of_norm_le z ?_).trans_eq ?_
      · filter_upwards [p.horizon.range] with s hs
        rw [Real.norm_eq_abs]
        refine (localBound r hA hx ⟨hs.1,hs.2.trans hd.2⟩).trans ?_
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2)
          (show 0 ≤ 19*A*s^2 by positivity)
        linarith only [h]
      · rw [integral_const_mul,p.horizon.unit,mul_one]
    rw [integral_sub hi (hp.const_mul _), integral_const_mul, e] at bound
    rw [← abs_neg]
    convert bound using 2
    ring
  · intro h
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂increments k := by
        apply integral_congr_ae
        filter_upwards [p.horizon.range] with s hs
        exact ite_eq_left (hs.2.trans h)
      _ = 0 := integral_zero _ _

#print axioms uniformExpansion

end NonLocalLib.Application.N3.Layer

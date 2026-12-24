module

public import NonLocalLib.Kernel.TestSplit
public import NonLocalLib.Kernel.PowerTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caccioppoli inequality with a tail

Apply a single positive-part test to a weak equation on the sum of the
interior and exterior measures. Both exterior directions are estimated
using the same majorant. The level has been subtracted from the input u.
For a lower truncation subtract the function from the level instead.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Caccioppoli

open PowerTest TestSplit MeasureTheory Filter

variable {X : Type*}

def multiplier (p : ℝ) (u φ : X → ℝ) (x : X) := clip (u x) * φ x ^ p

def gradient (p : ℝ) (u : X → ℝ) (x y : X) := flux p (u x) (u y)

def localized (p : ℝ) (u φ : X → ℝ) (k : X → X → ℝ) (z : X × X) :=
  k z.1 z.2 * |clip (u z.1) * φ z.1 - clip (u z.2) * φ z.2| ^ p

def error (p : ℝ) (u φ : X → ℝ) (a : X → X → ℝ) (z : X × X) :=
  a z.1 z.2 * max (clip (u z.1)) (clip (u z.2)) ^ p * |φ z.1 - φ z.2| ^ p

def tail (p : ℝ) (u : X → ℝ) (a : X → X → ℝ) (x y : X) :=
  a x y * clip (u y) ^ (p-1)

variable [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {u φ : X → ℝ} {k a : X → X → ℝ} {p B : ℝ}

structure Data (μ ν : Measure X) (p : ℝ) (u φ : X → ℝ)
    (k a : X → X → ℝ) (B : ℝ) : Prop where
  cutoff : ∀ x, 0 ≤ φ x
  exteriorZero : ∀ᵐ x ∂ν, φ x = 0
  nonnegative : ∀ x y, 0 ≤ k x y
  integrable : Integrable (test k (gradient p u) (multiplier p u φ)) ((μ+ν).prod (μ+ν))
  energy : Integrable (localized p u φ k) (μ.prod μ)
  remainder : Integrable (error p u φ a) (μ.prod μ)
  weighted : Integrable (multiplier p u φ) μ
  exterior : Integrable (fun z : X × X => tail p u a z.1 z.2 * multiplier p u φ z.1) (μ.prod ν)
  bound : ∀ᵐ x ∂μ, φ x ≠ 0 → (∫ y, tail p u a x y ∂ν) ≤ B

structure Admissible (μ ν : Measure X) (p : ℝ) (u φ : X → ℝ)
    (k a : X → X → ℝ) (B : ℝ) : Prop extends Data μ ν p u φ k a B where
  major : ∀ x y, k x y ≤ a x y
  reverse : ∀ x y, k y x ≤ a x y

def Subtest (μ ν : Measure X) (p : ℝ) (u φ : X → ℝ) (k : X → X → ℝ) :=
  (∫ z, test k (gradient p u) (multiplier p u φ) z ∂(μ+ν).prod (μ+ν)) ≤ 0

def Estimate (μ : Measure X) (p : ℝ) (u φ : X → ℝ) (k a : X → X → ℝ) (B : ℝ) :=
  (∫ z, localized p u φ k z ∂μ.prod μ) ≤
    2^p * (constant p * (∫ z, error p u φ a z ∂μ.prod μ) +
      4 * B * ∫ x, multiplier p u φ x ∂μ)

omit [SFinite μ] [SFinite ν] in
theorem inside (hp : 1 < p) (h : Admissible μ ν p u φ k a B) (z : X × X) :
    localized p u φ k z ≤ 2^p *
      (2 * test k (gradient p u) (multiplier p u φ) z + constant p * error p u φ a z) := by
  rcases z with ⟨x,y⟩
  have c := clipped hp (u x) (u y) (h.cutoff x) (h.cutoff y)
  have h0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 ≤ constant p * max (clip (u x)) (clip (u y))^p * |φ x-φ y|^p := by
    have := nonneg (u x)
    unfold constant
    positivity
  have hk := mul_le_mul_of_nonneg_right (h.major x y) hb
  apply (mul_le_mul_of_nonneg_left c (h.nonnegative x y)).trans
  simp only [test,gradient,multiplier,error]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 2^p by positivity)]

omit [SFinite μ] [SFinite ν] in
theorem outside (hp : 1 < p) (h : Admissible μ ν p u φ k a B) (z : X × X) :
    -(2 * (tail p u a z.1 z.2 * multiplier p u φ z.1)) ≤
      crossing k (gradient p u) (multiplier p u φ) z := by
  rcases z with ⟨x,y⟩
  have h1 := PowerTest.exterior hp (u x) (u y) (h.cutoff x)
  have hk := add_nonneg (h.nonnegative x y) (h.nonnegative y x)
  have ha : k x y + k y x ≤ 2*a x y := by linarith only [h.major x y,h.reverse x y]
  have hv := mul_nonneg (Real.rpow_nonneg (nonneg (u y)) (p-1))
    (mul_nonneg (nonneg (u x)) (Real.rpow_nonneg (h.cutoff x) p))
  simp only [tail,crossing,gradient,multiplier]
  linarith only [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_right ha hv]

theorem localize (hp : 1 < p) (h : Admissible μ ν p u φ k a B)
    (sub : Subtest μ ν p u φ k) : Estimate μ p u φ k a B := by
  let v := multiplier p u φ
  let f := test k (gradient p u) v
  let g := crossing k (gradient p u) v
  let w := fun z : X × X => tail p u a z.1 z.2 * v z.1
  have hn (x : X) : 0 ≤ v x :=
    mul_nonneg (nonneg _) (Real.rpow_nonneg (h.cutoff x) p)
  have ht : (∫ z, w z ∂μ.prod ν) ≤ B * ∫ x, v x ∂μ := by
    refine rows (w := tail p u a) hn h.weighted h.exterior ?_
    filter_upwards [h.bound] with x hx
    intro hv
    apply hx
    intro hz
    exact hv (by simp [v,multiplier,hz,Real.zero_rpow (zero_lt_one.trans hp).ne'])
  have hout : ∀ᵐ y ∂ν, v y = 0 := by
    filter_upwards [h.exteriorZero] with y hy
    simp [v,multiplier,hy,Real.zero_rpow (zero_lt_one.trans hp).ne']
  obtain ⟨hi,hg,split⟩ := parts (a := gradient p u) (fun x y => swap p (u x) (u y))
    hout h.integrable
  have testBound : (∫ z, f z ∂μ.prod μ) ≤ 2 * B * ∫ x, v x ∂μ := by
    have he : (∫ z, -(2 * w z) ∂μ.prod ν) ≤ ∫ z, g z ∂μ.prod ν :=
      integral_mono (h.exterior.const_mul 2).neg hg (outside hp h)
    rw [integral_neg, integral_const_mul] at he
    have ht' : (∫ z, f z ∂μ.prod μ) + (∫ z, g z ∂μ.prod ν) ≤ 0 := split.symm.trans_le sub
    linarith only [he,ht',ht]
  unfold Estimate
  have he : (∫ z, localized p u φ k z ∂μ.prod μ) ≤
      ∫ z, 2^p * (2 * f z + constant p * error p u φ a z) ∂μ.prod μ :=
    integral_mono h.energy (((hi.const_mul (2:ℝ)).add
      (h.remainder.const_mul (constant p))).const_mul _) (inside hp h)
  rw [integral_const_mul, integral_add (hi.const_mul (2:ℝ)) (h.remainder.const_mul _),
    integral_const_mul,integral_const_mul] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ _ + 4 * B * ∫ x, v x ∂μ
  linarith only [testBound]

def above (u : X → ℝ) (t : ℝ) (x : X) := u x - t
def below (u : X → ℝ) (t : ℝ) (x : X) := t - u x

def pairing (μ ν : Measure X) (k : X → X → ℝ) (p : ℝ) (u v : X → ℝ) : ℝ :=
  ∫ z, test k (gradient p u) v z ∂(μ+ν).prod (μ+ν)

omit [SFinite μ] [SFinite ν] in
theorem shift_above (t : ℝ)
    (h : pairing μ ν k p u (multiplier p (above u t) φ) ≤ 0) :
    Subtest μ ν p (above u t) φ k := by
  have eq : gradient p (above u t) = gradient p u := by
    funext x y
    simp only [gradient, PowerTest.flux, above, sub_sub_sub_cancel_right]
  rw [Subtest,eq]
  exact h

omit [SFinite μ] [SFinite ν] in
theorem shift_below (t : ℝ)
    (h : 0 ≤ pairing μ ν k p u (multiplier p (below u t) φ)) :
    Subtest μ ν p (below u t) φ k := by
  let v := multiplier p (below u t) φ
  have eq : test k (gradient p (below u t)) v = fun z => -test k (gradient p u) v z := by
    funext z
    simp only [test,gradient, PowerTest.flux, below, sub_sub_sub_cancel_left]
    ring
  change (∫ z, test k (gradient p (below u t)) v z ∂(μ+ν).prod (μ+ν)) ≤ 0
  rw [eq,integral_neg,neg_nonpos]
  exact h

end NonLocalLib.Kernel.Caccioppoli

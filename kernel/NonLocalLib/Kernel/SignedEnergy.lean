module

public import NonLocalLib.Kernel.SignedTest
public import NonLocalLib.Kernel.TestSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization with an ellipticity factor

The reference weight w can be singular off the diagonal limit. K may
depend on the chosen solution. The integral and ellipticity hypotheses
refer to that single choice. Signs of both u and φ are arbitrary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SignedTest
open PowerTest TestSplit MeasureTheory

variable {X : Type*}
def v (p : ℝ) (u φ : X → ℝ) (x : X) := u x * |φ x|^p
def weighted (p : ℝ) (u φ : X → ℝ) (x : X) := |u x| * |φ x|^p
def grad (p : ℝ) (u : X → ℝ) (x y : X) := flux p (u x) (u y)
def energy (p : ℝ) (u φ : X → ℝ) (w : X → X → ℝ) (z : X × X) :=
  w z.1 z.2 * |u z.1 * φ z.1 - u z.2 * φ z.2|^p
def residual (p : ℝ) (u φ : X → ℝ) (w : X → X → ℝ) (z : X × X) :=
  w z.1 z.2 * max |u z.1| |u z.2| ^ p * |φ z.1 - φ z.2|^p
def row (p : ℝ) (u : X → ℝ) (w : X → X → ℝ) (x y : X) :=
  w x y * |u y|^(p-1)

structure Elliptic (k w : X → X → ℝ) (L : ℝ) : Prop where
  pos : 0 ≤ L
  kernel : ∀ x y, 0 ≤ k x y
  lower : ∀ x y, w x y ≤ L*k x y
  upper : ∀ x y, k x y ≤ L*w x y
  back : ∀ x y, k y x ≤ L*w x y

variable {u φ : X → ℝ} {k w : X → X → ℝ} {p B L : ℝ}

theorem core (hp : 1 < p) (h : Elliptic k w L) (z : X × X) :
    energy p u φ w z ≤ 2^p * L *
      (2 * test k (grad p u) (v p u φ) z + L * cost p * residual p u φ w z) := by
  rcases z with ⟨x,y⟩
  have c := interior hp (u x) (u y) (φ x) (φ y)
  have hL := h.pos
  have hk := h.kernel x y
  have hp' := zero_lt_one.trans hp
  have cap : 0 ≤ cost p * max |u x| |u y| ^ p * |φ x-φ y|^p := by
    unfold cost
    positivity
  have h0 := mul_le_mul_of_nonneg_right (h.lower x y)
    (Real.rpow_nonneg (abs_nonneg (u x * φ x - u y * φ y)) p)
  have h1 := mul_le_mul_of_nonneg_left c (mul_nonneg hL hk)
  have h2 := mul_le_mul_of_nonneg_right (h.upper x y) cap
  simp only [energy,test,grad,v,residual]
  linarith only [h0,h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2^p*L by positivity)]

theorem boundary (hp : 1 < p) (h : Elliptic k w L) (z : X × X) :
    -(2 * L * (row p u w z.1 z.2 * weighted p u φ z.1)) ≤
      crossing k (grad p u) (v p u φ) z := by
  rcases z with ⟨x,y⟩
  have hx := SignedTest.exterior hp (u x) (u y)
  have ha : k x y + k y x ≤ 2 * L * w x y := by linarith only [h.upper x y,h.back x y]
  have h1 := mul_le_mul_of_nonneg_left hx (add_nonneg (h.kernel x y) (h.kernel y x))
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ |u y|^(p-1)*|u x| by positivity)
  have hi : -(2 * L * w x y * (|u y|^(p-1) * |u x|)) ≤
      (k x y+k y x) * (flux p (u x) (u y) * u x) := by linarith only [h1,h2]
  simp only [row,weighted,crossing,grad,v]
  linarith only [mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (abs_nonneg (φ x)) p)]

variable [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]

structure FiniteTest (μ ν : Measure X) (p : ℝ) (u φ : X → ℝ)
    (k w : X → X → ℝ) (B : ℝ) : Prop where
  exteriorZero : ∀ᵐ x ∂ν, φ x = 0
  integrable : Integrable (test k (grad p u) (v p u φ)) ((μ+ν).prod (μ+ν))
  interior : Integrable (energy p u φ w) (μ.prod μ)
  remainder : Integrable (residual p u φ w) (μ.prod μ)
  localWeight : Integrable (weighted p u φ) μ
  exterior : Integrable (fun z : X × X => row p u w z.1 z.2 * weighted p u φ z.1) (μ.prod ν)
  bound : ∀ᵐ x ∂μ, φ x ≠ 0 → (∫ y, row p u w x y ∂ν) ≤ B

theorem localize (hp : 1 < p) (h : Elliptic k w L) (d : FiniteTest μ ν p u φ k w B)
    {F : ℝ} (weak : (∫ z, test k (grad p u) (v p u φ) z ∂(μ+ν).prod (μ+ν)) ≤ F) :
    (∫ z, energy p u φ w z ∂μ.prod μ) ≤ 2^p * L * (2 * F +
      L * (cost p * (∫ z, residual p u φ w z ∂μ.prod μ) +
        4 * B * ∫ x, weighted p u φ x ∂μ)) := by
  let f := test k (grad p u) (v p u φ)
  let g := crossing k (grad p u) (v p u φ)
  let b := fun z : X × X => row p u w z.1 z.2 * weighted p u φ z.1
  have hL := h.pos
  have ht : (∫ z, b z ∂μ.prod ν) ≤ B * ∫ x, weighted p u φ x ∂μ := by
    refine rows (w := row p u w) (fun _ => by unfold weighted; positivity)
      d.localWeight d.exterior ?_
    filter_upwards [d.bound] with x hx
    exact fun hn => hx (fun hz => hn (by simp [weighted,hz,Real.zero_rpow (zero_lt_one.trans hp).ne']))
  have hout : ∀ᵐ y ∂ν, v p u φ y = 0 := by
    filter_upwards [d.exteriorZero] with y hy
    simp [v,hy,Real.zero_rpow (zero_lt_one.trans hp).ne']
  obtain ⟨hi,hg,split⟩ := parts (a := grad p u) (fun x y => swap p (u x) (u y))
    hout d.integrable
  have he : (∫ z, -(2 * L * b z) ∂μ.prod ν) ≤ ∫ z, g z ∂μ.prod ν :=
    integral_mono (d.exterior.const_mul _).neg hg (boundary hp h)
  rw [integral_neg, integral_const_mul] at he
  have ht' : (∫ z, f z ∂μ.prod μ) + (∫ z, g z ∂μ.prod ν) ≤ F := split.symm.trans_le weak
  have he' : (∫ z, energy p u φ w z ∂μ.prod μ) ≤
      ∫ z, 2^p * L * (2 * f z + L * cost p * residual p u φ w z) ∂μ.prod μ :=
    integral_mono d.interior (((hi.const_mul (2:ℝ)).add
      (d.remainder.const_mul (L * cost p))).const_mul _) (core hp h)
  rw [integral_const_mul, integral_add (hi.const_mul (2:ℝ)) (d.remainder.const_mul _),
    integral_const_mul,integral_const_mul] at he'
  apply he'.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [he,ht',mul_le_mul_of_nonneg_left ht hL]

end NonLocalLib.Kernel.SignedTest

module

public import NonLocalLib.Application.F5ReductionStrain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, height and column estimates for the extension
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

/-- Horizontal and vertical derivatives of the Poisson kernel, with
x the observation point and y the integration variable. -/
def horizontalK (s : ℝ) (x : X) (t : ℝ) (y : X) :=
  ((n+s) * poissonAt s t (y-x) / (t^2 + ‖y-x‖^2)) • (y-x)

def verticalK (s : ℝ) (x : X) (t : ℝ) (y : X) :=
  poissonAt s t (y-x) * rayFactor s t 0 (y-x)

def gradX (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  ∫ y in E, horizontalK s x t y

def gradT (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  ∫ y in E, verticalK s x t y

def costK (n : ℕ) (s : ℝ) := n+2*s

theorem gradient_bounds (hs : 0 < s) (ht : 0 < t) (x y : X) :
    ‖horizontalK s x t y‖ ≤ costK n s / t * poissonAt s t (y-x) ∧
    ‖verticalK s x t y‖ ≤ costK n s / t * poissonAt s t (y-x) := by
  have hh := poisson_pos ht (y-x) s
  have hd : 0 < t^2+‖y-x‖^2 := by positivity
  constructor
  · have h₁ : t * ‖y-x‖ ≤ t^2+‖y-x‖^2 := by nlinarith [sq_nonneg (t-‖y-x‖)]
    rw [horizontalK,norm_smul_of_nonneg (by positivity)]
    refine le_trans (b:=((n:ℝ)+s)/t * poissonAt s t (y-x)) ?_
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by unfold costK;linarith)
        ht.le) hh.le)
    field_simp
    linarith
  rw [verticalK,norm_mul,Real.norm_of_nonneg hh.le,Real.norm_eq_abs,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hh.le
  refine (factor_le hs ht _ _).trans ?_
  rw [norm_zero,add_zero,mul_one,costK]
  exact le_of_eq (by ring)

theorem horizontal_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    Integrable (horizontalK s x t) vol := by
  refine ((poisson_int hs ht x).const_mul (costK n s / t)).mono' ?_
    (ae_of_all _ fun y => (gradient_bounds hs ht x y).1)
  unfold horizontalK poissonAt
  exact (by fun_prop : Measurable (fun y : X =>
    ((n+s) * (t^s * (t^2+‖y-x‖^2)^((-(n:ℝ)-s)/2)) /
      (t^2 + ‖y-x‖^2)) • (y-x))).aestronglyMeasurable

theorem vertical_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    Integrable (verticalK s x t) vol := by
  refine ((poisson_int hs ht x).const_mul (costK n s / t)).mono' ?_
    (ae_of_all _ fun y => (gradient_bounds hs ht x y).2)
  apply Measurable.aestronglyMeasurable
  unfold verticalK poissonAt rayFactor
  fun_prop

#print axioms gradient_bounds
#print axioms horizontal_int
#print axioms vertical_int

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem ray_dot (s : ℝ) (t : ℝ) (w y : X) :
    raySlope s w t y = ⟪w,horizontalK s (t • w) t y⟫ + verticalK s (t • w) t y := by
  simp only [raySlope,horizontalK,verticalK,rayFactor,real_inner_smul_right,
    inner_zero_right,sub_zero,real_inner_comm w (y - t • w)]
  ring

theorem ray_grad [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (ht : 0 < t) (w : X) :
    deriv (ray s E w) t = ⟪w,gradX s E (t • w) t⟫ + gradT s E (t • w) t := by
  have hi := (horizontal_int hs ht (t • w)).restrict (s:=E)
  rw [(smooth_lift hs he w ht).1.deriv,gradX,gradT,← integral_inner hi,
    ← integral_add (hi.const_inner w) (vertical_int hs ht (t • w)).restrict]
  exact integral_congr_ae (ae_of_all _ fun y => ray_dot s t w y)

theorem ray_const (w : X) (t s : ℝ) :
    ray s univ w t = ∫ z : X, liftWeight s z := by
  simp [ray]

theorem horiz_cancel (x : X) (s t : ℝ) : (∫ y, horizontalK s x t y) = 0 := by
  let F := fun y : X => horizontalK s x t (x+y)
  have h : (∫ y, F (-y)) = -(∫ y, F y) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [F,horizontalK,poissonAt]
  rw [integral_neg_eq_self] at h
  have hh : (∫ y, F y) = 0 := by
    have ht : (2:ℝ) • (∫ y, F y) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  simpa only [F,integral_add_left_eq_self] using hh

theorem vert_cancel [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    (∫ y, verticalK s x t y) = 0 := by
  let w := t⁻¹ • x
  have h := ray_grad hs MeasurableSet.univ ht w
  have h₀ : ray s univ w = fun _ => ∫ z : X, liftWeight s z := funext fun t => ray_const w t s
  have hw : t • w = x := smul_inv_smul₀ ht.ne' x
  rw [h₀,deriv_const,hw,gradX,gradT,setIntegral_univ,setIntegral_univ,horiz_cancel,
    inner_zero_right,zero_add] at h
  exact h.symm

#print axioms ray_dot
#print axioms ray_grad
#print axioms ray_const
#print axioms horiz_cancel
#print axioms vert_cancel

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def liftMass (n : ℕ) (s : ℝ) := ∫ y : Space n, liftWeight s y

theorem poisson_mass (x : X) (s : ℝ) (ht : 0 < t) :
    (∫ y, poissonAt s t (y-x)) = liftMass n s := by
  have h := extension_ray MeasurableSet.univ ht (t⁻¹ • x) s
  rw [smul_inv_smul₀ ht.ne',extensionAt,setIntegral_univ,ray_const] at h
  exact h

theorem middle_kernel (s : ℝ) (ht : 0 < t) (x : X) :
    poissonAt s t x ^ 2 = poissonAt (s/2) t x * poissonAt (3*s/2) t x := by
  let p := fun s : ℝ => (-(n:ℝ)-s)/2
  let r := t^2+‖x‖^2
  have hr : 0 < r := by unfold r; positivity
  change (t^s*r^(p s))^2 = (t^(s/2)*r^(p (s/2))) * (t^(3*s/2)*r^(p (3*s/2)))
  rw [mul_pow,mul_mul_mul_comm,← Real.rpow_add ht,← Real.rpow_add hr,
    sq,sq,← Real.rpow_add ht,← Real.rpow_add hr]
  unfold p
  ring_nf

theorem kernel_mix (s : ℝ) (ht : 0 < t) (x : X) (b : ℝ) :
    2*b*poissonAt s t x ≤ b^2*poissonAt (s/2) t x + poissonAt (3*s/2) t x := by
  apply le_of_mul_le_mul_left _ (poisson_pos ht x (s/2))
  nlinarith [sq_nonneg (b * poissonAt (s/2) t x - poissonAt s t x),middle_kernel s ht x]

/-- Cauchy with two different Poisson orders. The extra half-order in
the last factor is used to sum the small heights. -/
theorem lift_sq [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) (E : Set X) :
    extensionAt s E x t ^ 2 ≤ liftMass n (s/2) * extensionAt (3*s/2) E x t := by
  let b := extensionAt s E x t / liftMass n (s/2)
  have hp : 0 < liftMass n (s/2) := liftWeight_mass (half_pos hs)
  have h₁ := (poisson_int (half_pos hs) ht x)
  have h₂ := (poisson_int (by positivity : 0 < 3*s/2) ht x)
  have h₃ := (poisson_int hs ht x)
  have h := integral_mono (μ:=(vol).restrict E)
    (h₃.restrict.const_mul (2*b))
    (((h₁.restrict).const_mul (b^2)).add h₂.restrict) (fun y => kernel_mix s ht (y-x) b)
  simp only [Pi.add_apply,integral_add ((h₁.restrict (s:=E)).const_mul (b^2)) h₂.restrict,
    integral_const_mul] at h
  have hb : extensionAt (s/2) E x t ≤ liftMass n (s/2) :=
    (setIntegral_le_integral h₁ (ae_of_all _ fun y => (poisson_pos ht _ _).le)).trans_eq
      (poisson_mass x _ ht)
  change 2*b*extensionAt s E x t ≤ b^2*extensionAt (s/2) E x t + extensionAt (3*s/2) E x t at h
  replace h := h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg b)) le_rfl)
  unfold b at h
  field_simp at h
  rw [mul_comm s 3] at h
  linarith

#print axioms poisson_mass
#print axioms middle_kernel
#print axioms kernel_mix
#print axioms lift_sq

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def gradientSize (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  ‖gradX s E x t‖^2 + (gradT s E x t)^2

def prefactor (n : ℕ) (s : ℝ) := 2*(costK n s)^2 * liftMass n (s/2)

def opposite (E : Set X) (x : X) := if x ∈ E then Eᶜ else E

theorem gradient_flip [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (ht : 0 < t)
    (x : X) : gradientSize s (opposite E x) x t = gradientSize s E x t := by
  unfold opposite
  split
  · have h₁ : gradX s Eᶜ x t = -gradX s E x t := by
      rw [eq_neg_iff_add_eq_zero,gradX,gradX,add_comm,
        integral_add_compl he (horizontal_int hs ht x),horiz_cancel]
    have h₂ : gradT s Eᶜ x t = -gradT s E x t := by
      rw [eq_neg_iff_add_eq_zero,gradT,gradT,add_comm,
        integral_add_compl he (vertical_int hs ht x),vert_cancel hs ht]
    rw [gradientSize,gradientSize,h₁,h₂,norm_neg,neg_sq]
  rfl

theorem gradient_sq [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) (E : Set X) :
    gradientSize s E x t ≤ 2 * (costK n s/t)^2 * extensionAt s E x t ^ 2 := by
  let c := costK n s/t
  have hi := ((poisson_int hs ht x).const_mul c).restrict (s:=E)
  have h₁ : ‖gradX s E x t‖ ≤ c * extensionAt s E x t := by
    rw [gradX,extensionAt,← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (horizontal_int hs ht x).restrict.norm hi fun y =>
        (gradient_bounds hs ht x y).1)
  have h₂ : ‖gradT s E x t‖ ≤ c * extensionAt s E x t := by
    rw [gradT,extensionAt,← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (vertical_int hs ht x).restrict.norm hi fun y =>
        (gradient_bounds hs ht x y).2)
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [Real.norm_eq_abs,sq_abs] at h₂'
  unfold gradientSize
  dsimp only [c] at h₁' h₂'
  linarith

#print axioms gradient_flip
#print axioms gradient_sq

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def heightCost (n : ℕ) (s r t : ℝ) :=
  t^(s/2-1) * (t^2+r^2)^((-(n:ℝ)-3*s/2)/2)

theorem cost_from_kernel (ht : 0 < t) (s : ℝ) (x : X) :
    t^(-1-s) * poissonAt (3*s/2) t x = heightCost n s ‖x‖ t := by
  rw [poissonAt,heightCost,← mul_assoc,← Real.rpow_add ht]
  rw [show -1-s+3*s/2 = s/2-1 by ring]

theorem weighted_gradient [NeZero n] (hs : 0 < s) (ht : 0 < t) (he : MeasurableSet E)
    (x : X) : t^(1-s) * gradientSize s E x t ≤ prefactor n s *
      ∫ y in opposite E x, heightCost n s ‖y-x‖ t := by
  let F := opposite E x
  rw [← gradient_flip hs he ht x]
  have h₁ := gradient_sq hs ht x F
  have h₂ := lift_sq hs ht x F
  calc
    _ ≤ t^(1-s) * (2*(costK n s/t)^2 * (liftMass n (s/2) *
        extensionAt (3*s/2) F x t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = prefactor n s * (t^(-1-s) * extensionAt (3*s/2) F x t) := by
      have ht' : t^(1-s) = t^(-1-s)*t^2 := by
        rw [← Real.rpow_natCast t 2,← Real.rpow_add ht]
        push_cast
        rw [show -1-s+2 = 1-s by ring]
      rw [ht',prefactor]
      field_simp
    _ = _ := by
      rw [extensionAt,← integral_const_mul]
      exact congrArg (fun z => prefactor n s*z) (integral_congr_ae
        (ae_of_all _ fun y => cost_from_kernel ht s (y-x)))

theorem height_scale (hr : 0 < r) (ht : 0 < t) (s : ℝ) (n : ℕ) :
    heightCost n s r (r*t) = r^(-1-(n:ℝ)-s) * heightCost n s 1 t := by
  unfold heightCost
  rw [mul_pow,show r^2*t^2 + r^2 = r^2*(t^2+1^2) by ring,
    Real.mul_rpow hr.le ht.le,Real.mul_rpow (by positivity) (by positivity),
    mul_mul_mul_comm,← Real.rpow_natCast r 2,← Real.rpow_mul hr.le,← Real.rpow_add hr]
  push_cast
  ring_nf

#print axioms cost_from_kernel
#print axioms weighted_gradient
#print axioms height_scale

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def columnCost (n : ℕ) (s : ℝ) :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (heightCost n s 1 t)

theorem column_finite (n : ℕ) (hs : 0 < s) : columnCost n s < ∞ := by
  let p := (-(n:ℝ)-3*s/2)/2
  have hp : p < 0 := by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hm : Measurable (heightCost n s 1) := by unfold heightCost; fun_prop
  have hi : IntegrableOn (heightCost n s 1) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    apply IntegrableOn.union
    · have h : IntegrableOn (fun t : ℝ => t^(s/2-1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s/2-1)).1
      refine h.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := ht.1
      unfold heightCost
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) hp.le)
    · have h : IntegrableOn (fun t : ℝ => t^(-1-(n:ℝ)-s)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α:=ℝ) n]) zero_lt_one
      refine h.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' := zero_lt_one.trans (show 1 < t from ht)
      rw [heightCost,Real.norm_of_nonneg (by positivity)]
      have h₁ : (t^2+1^2)^p ≤ (t^2)^p :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp.le
      refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t^(s/2-1) by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast t 2,← Real.rpow_mul ht'.le,← Real.rpow_add ht']
      unfold p
      push_cast
      ring_nf
  unfold columnCost
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0:ℝ) < t := ht
  unfold heightCost
  positivity

#print axioms column_finite

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem haar_subst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hr : 0 < r) (F : V → ℝ≥0∞) :
    (∫⁻ x, F x ∂μ) = ENNReal.ofReal (r^Module.finrank ℝ V) * ∫⁻ z, F (r • z) ∂μ := by
  let e : V ≃ᵐ V := (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv
  have hm : Measure.map e μ = ENNReal.ofReal (r^Module.finrank ℝ V)⁻¹ • μ := by
    change Measure.map (fun x : V => r • x) μ = _
    rw [Measure.map_addHaar_smul μ hr.ne',abs_of_pos (by positivity)]
  change _ = _ * ∫⁻ z, F (e z) ∂μ
  rw [← lintegral_map_equiv F e,hm,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]

theorem integrate_column (n : ℕ) (s : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (heightCost n s r t)) =
      ENNReal.ofReal (r^(-(n:ℝ)-s)) * columnCost n s := by
  rw [← lintegral_indicator measurableSet_Ioi,haar_subst volume hr,
    Module.finrank_self,pow_one,columnCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioi,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [smul_eq_mul]
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr (mul_pos hr ht)),indicator_of_mem (mem_Ioi.mpr ht),
      height_scale hr ht,ENNReal.ofReal_mul (by positivity),← mul_assoc,
      ← ENNReal.ofReal_mul hr.le,mul_comm r (r^(_ : ℝ)),← Real.rpow_add_one hr.ne']
    rw [show -1-(n:ℝ)-s+1 = -(n:ℝ)-s by ring]
  have hm : r*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp ht)
  rw [indicator_of_notMem (show r*t ∉ Ioi (0:ℝ) from not_lt.mpr hm),mul_zero,
    indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),mul_zero]

#print axioms haar_subst
#print axioms integrate_column

end NonLocalLib.Application.F5.Reduction

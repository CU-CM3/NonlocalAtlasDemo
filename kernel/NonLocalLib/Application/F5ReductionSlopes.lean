module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Application.F5ReductionTrace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, differentiating the extended function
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

/-- Poisson density before division by its total mass. -/
def poissonAt (s t : ℝ) (x : X) := t^s * (t^2+‖x‖^2)^((-(n:ℝ)-s)/2)

theorem poisson_pos (ht : 0 < t) (x : X) (s : ℝ) : 0 < poissonAt s t x := by
  unfold poissonAt
  positivity

theorem poisson_scale (ht : 0 < t) (z : X) (s : ℝ) :
    poissonAt s t (t • z) = (t^n)⁻¹ * liftWeight s z := by
  rw [poissonAt,norm_smul_of_nonneg ht.le,mul_pow,
    show t^2 + t^2*‖z‖^2 = t^2*(1+‖z‖^2) by ring,
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
  unfold liftWeight
  congr 1
  rw [← Real.rpow_natCast t 2,← Real.rpow_mul ht.le,← Real.rpow_add ht,
    ← Real.rpow_natCast t n,← Real.rpow_neg ht.le]
  push_cast
  ring_nf

def extensionAt (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  ∫ y in E, poissonAt s t (y-x)

theorem extension_ray (hs : MeasurableSet E) (ht : 0 < t) (v : X) (s : ℝ) :
    extensionAt s E (t • v) t = ray s E v t := by
  let F := E.indicator (fun y => poissonAt s t (y - t • v))
  have h₁ := Measure.integral_comp_smul vol F t
  rw [show Module.finrank ℝ X = n by simp [Space],abs_of_pos (by positivity),
    smul_eq_mul,← integral_add_left_eq_self (μ:=vol) (fun x => F (t • x)) v] at h₁
  have h₂ : (∫ z, F (t • (v+z))) = (t^n)⁻¹ * ray s E v t := by
    rw [ray,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : t • (v+z) ∈ E
    · rw [show F (t • (v+z)) = _ from indicator_of_mem h _,
        indicator_of_mem h,smul_add,add_sub_cancel_left,poisson_scale ht]
    unfold F
    rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  rw [h₂] at h₁
  rw [extensionAt,← integral_indicator hs]
  exact mul_left_cancel₀ (by positivity : (t^n)⁻¹ ≠ 0) h₁.symm

#print axioms poisson_pos
#print axioms poisson_scale
#print axioms extension_ray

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

def rayFactor (s t : ℝ) (v x : X) :=
  s/t - ((n:ℝ) + s) * (t-⟪x,v⟫) / (t^2+‖x‖^2)

def raySlope (s : ℝ) (v : X) (t : ℝ) (y : X) :=
  poissonAt s t (y-t • v) * rayFactor s t v (y-t • v)

theorem ray_kernel_deriv (s : ℝ) (v y : X) (ht : 0 < t) :
    HasDerivAt (fun z => poissonAt s z (y-z • v)) (raySlope s v t y) t := by
  have h : HasDerivAt (fun z : ℝ => z^2+‖y-z • v‖^2)
      (2*t-2*⟪y-t • v,v⟫) t := by
    have hy : HasDerivAt (fun z : ℝ => y-z • v) (-v) t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_sub y
    simpa [sub_eq_add_neg] using! (hasDerivAt_pow 2 t).add (HasDerivAt.norm_sq hy)
  let p := (-(n:ℝ)-s)/2
  have h₁ := h.rpow_const (p:=p) (Or.inl (by positivity))
  have h₂ := Real.hasDerivAt_rpow_const (p:=s) (Or.inl ht.ne')
  have he : 0 < t^2+‖y-t • v‖^2 := by positivity
  convert h₂.mul h₁ using 1
  · rfl
  dsimp only [raySlope,poissonAt,rayFactor,p]
  rw [Real.rpow_sub_one ht.ne',Real.rpow_sub_one he.ne']
  field_simp
  ring

theorem factor_le (hs : 0 < s) (ht : 0 < t) (v x : X) :
    |rayFactor s t v x| ≤ (s + ((n:ℝ)+s) * (1+‖v‖)) / t := by
  have h : 0 < t^2 + ‖x‖^2 := by positivity
  have h₁ : |t - ⟪x,v⟫| ≤ t + ‖x‖*‖v‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos ht]
    exact add_le_add_right (abs_real_inner_le_norm _ _) _
  have h₂ : t*|t-⟪x,v⟫| ≤ (1+‖v‖)*(t^2 + ‖x‖^2) := by
    have h₃ : t * ‖x‖ ≤ t^2+‖x‖^2 := by nlinarith [sq_nonneg (t-‖x‖)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_right h₃ (norm_nonneg v)]
  unfold rayFactor
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos hs,abs_of_pos ht,abs_of_pos h,
    abs_of_pos (by positivity : 0 < (n:ℝ)+s),add_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ h ht]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)+s by positivity)]

#print axioms ray_kernel_deriv
#print axioms factor_le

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

variable {a b M : ℝ}

theorem radius_control (ha : 0 < a) (ht : a ≤ t) (hx : ‖x‖ ≤ M) (y : X) :
    1+‖y‖^2 ≤ ((1+2*M^2)/a^2 + 2)*(t^2+‖y-x‖^2) := by
  have h₁ : ‖y‖ ≤ ‖y-x‖+M := calc
    _ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-x‖+M := (norm_add_le _ _).trans (by linarith)
  have h₂ : ‖y‖^2 ≤ 2*‖y-x‖^2+2*M^2 := by
    nlinarith [sq_nonneg (‖y-x‖-M),norm_nonneg y]
  have h₃ : 1+2*M^2 ≤ (1+2*M^2)/a^2*(t^2+‖y-x‖^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith [sq_nonneg t]

theorem poisson_bound (hs : 0 < s) (ha : 0 < a) (ht : a ≤ t) (hb : t ≤ b)
    (hx : ‖x‖ ≤ M) (y : X) :
    poissonAt s t (y-x) ≤ (b^s * ((1+2*M^2)/a^2 + 2)^(((n:ℝ)+s)/2)) *
      liftWeight s y := by
  let k := (1+2*M^2)/a^2 + 2
  let p := ((n:ℝ)+s)/2
  have hk : 0 < k := by unfold k; positivity
  have hp : 0 < p := by unfold p; positivity
  have ht' := ha.trans_le ht
  have h : (t^2+‖y-x‖^2)^(-p) ≤ k^p*(1+‖y‖^2)^(-p) := by
    have h₁ := Real.rpow_le_rpow (by positivity) (radius_control ha ht hx y) hp.le
    rw [Real.mul_rpow hk.le (by positivity)] at h₁
    rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),
      ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h₁
  unfold poissonAt liftWeight
  rw [show (-(n:ℝ)-s)/2 = -p by unfold p;ring,mul_assoc]
  exact mul_le_mul (Real.rpow_le_rpow ht'.le hb hs.le) h (by positivity)
    (Real.rpow_nonneg (ht'.trans_le hb).le _)

#print axioms radius_control
#print axioms poisson_bound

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

variable {a b : ℝ}

theorem slope_envelope (hs : 0 < s) (ha : 0 < a) (b : ℝ) (v : X) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y : X, ‖raySlope s v t y‖ ≤ C * liftWeight s y := by
  let M := b*‖v‖
  let B := b^s * ((1+2*M^2)/a^2 + 2)^(((n:ℝ)+s)/2)
  let c := (s + ((n:ℝ)+s) * (1+‖v‖))/a
  refine ⟨B*c,?_⟩
  intro t ht y
  have ht' := ha.trans_le ht.1
  have hx : ‖t • v‖ ≤ M := by
    rw [norm_smul_of_nonneg ht'.le]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  have h₁ : poissonAt s t (y-t • v) ≤ B * liftWeight s y := poisson_bound hs ha ht.1 ht.2 hx y
  have h₂ : |rayFactor s t v (y-t • v)| ≤ c :=
    (factor_le hs ht' _ _).trans (div_le_div_of_nonneg_left (by positivity) ha ht.1)
  rw [raySlope,norm_mul,Real.norm_of_nonneg (poisson_pos ht' _ s).le,Real.norm_eq_abs,
    mul_right_comm B]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((poisson_pos ht' _ _).le.trans h₁)

theorem poisson_cont (s : ℝ) (ht : 0 < t) (x : X) :
    Continuous (fun y => poissonAt s t (y-x)) := by
  unfold poissonAt
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) ?_)
  intro y
  exact Or.inl (by positivity)

theorem slope_meas (s : ℝ) (ht : 0 < t) (v : X) : Continuous (raySlope s v t) := by
  refine (poisson_cont s ht _).mul ?_
  unfold rayFactor
  refine continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro y
  positivity

theorem slope_cont (s : ℝ) (ht : 0 < t) (v y : X) :
    ContinuousAt (fun t => raySlope s v t y) t := by
  unfold raySlope poissonAt rayFactor
  fun_prop (disch:=first | positivity | exact Or.inl (by positivity))

theorem poisson_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    Integrable (fun y => poissonAt s t (y-x)) vol := by
  apply ((liftWeight_int (n:=n) hs).const_mul
    (t^s * ((1+2*‖x‖^2)/t^2 + 2)^(((n:ℝ)+s)/2))).mono'
      (poisson_cont s ht x).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (poisson_pos ht _ _).le]
  exact poisson_bound hs ht le_rfl le_rfl le_rfl y

#print axioms slope_envelope
#print axioms poisson_cont
#print axioms slope_meas
#print axioms slope_cont
#print axioms poisson_int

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

theorem smooth_lift [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (v : X) (ht : 0 < t) :
    HasDerivAt (ray s E v) (∫ y in E, raySlope s v t y) t ∧
    ContinuousAt (fun z => ∫ y in E, raySlope s v z y) t := by
  have hj : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  have ha := half_pos ht
  obtain ⟨C,hC⟩ := slope_envelope hs ha (2*t) v
  have hi : Integrable (fun y : X => C * liftWeight s y) ((vol).restrict E) :=
    ((liftWeight_int hs).const_mul C).restrict
  constructor
  · have hx : ray s E v =ᶠ[𝓝 t] fun z => ∫ y in E, poissonAt s z (y-z • v) :=
      (lt_mem_nhds ht).mono fun z hz => (extension_ray he hz v s).symm
    refine HasDerivAt.congr_of_eventuallyEq ?_ hx
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun z y => poissonAt s z (y-z • v)) (F':=raySlope s v) hj
      ((lt_mem_nhds ht).mono fun z hz => (poisson_cont s hz _).aestronglyMeasurable)
      (poisson_int hs ht _).restrict (slope_meas s ht v).aestronglyMeasurable
      (ae_of_all _ fun y z hz => hC z hz y) hi ?_).2
    exact ae_of_all _ fun y z hz => ray_kernel_deriv s v y (ha.trans_le hz.1)
  refine continuousAt_of_dominated
    ((lt_mem_nhds ht).mono fun z hz => (slope_meas s hz v).aestronglyMeasurable)
    (Eventually.mono hj fun z hz => ae_of_all _ (hC z hz)) hi ?_
  exact ae_of_all _ fun y => slope_cont s ht v y

theorem ray_smooth [NeZero n] (hs : 0 < s) (he : MeasurableSet E) : smoothRays s E := by
  intro w
  constructor
  · exact fun _ ht => (smooth_lift hs he w ht).1.differentiableAt.differentiableWithinAt
  refine ContinuousOn.congr (f:=fun t => ∫ y in E, raySlope s w t y)
    (fun _ ht => (smooth_lift hs he w ht).2.continuousWithinAt) ?_
  exact fun _ ht => (smooth_lift hs he w ht).1.deriv

#print axioms smooth_lift
#print axioms ray_smooth

end NonLocalLib.Application.F5.Reduction

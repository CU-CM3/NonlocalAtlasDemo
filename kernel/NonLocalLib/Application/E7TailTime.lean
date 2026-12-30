module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import NonLocalLib.Application.E7TailBalance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · An integrating factor for the cubic test
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

def growing (C t b : ℝ) := exp (C*t) * b

def escalator (A η C : ℝ) (e : E) (t : ℝ) :=
  cap (growing C t A) (growing C t η) e

def stock (A η C : ℝ) (e : E) (W : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  exp (-3*C*t) * max (W t x - escalator A η C e t x) 0 ^ 3

def rateWork (A η C : ℝ) (e : E) (W H : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  (3*exp (-3*C*t)) * (weight (growing C t A) (growing C t η) e (W t) x *
    (H t x - C*W t x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem escalator_eq (A η C : ℝ) (e : E) (t : ℝ) (x : E) :
    escalator A η C e t x = exp (C*t) * cap A η e x := by
  unfold escalator growing cap plane; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stock_ac (hw : AbsolutelyContinuousOnInterval (fun t => W t x) 0 T)
    (A η C : ℝ) (e : E) : AbsolutelyContinuousOnInterval (fun t => stock A η C e W t x) 0 T := by
  have hz : AbsolutelyContinuousOnInterval (fun t => escalator A η C e t x) 0 T := by
    simp_rw [escalator_eq]
    apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  have he : AbsolutelyContinuousOnInterval (fun t => exp (-3*C*t)) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  have hv : AbsolutelyContinuousOnInterval (fun t => max (W t x - escalator A η C e t x) 0) 0 T :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval (hw.sub hz)
  convert he.mul ((hv.mul hv).mul hv) using 1
  funext t; simp only [stock,pow_succ,pow_zero,one_mul,Pi.mul_apply]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stock_rate (hw : HasDerivAt (fun t => W t x) (H t x) t)
    (A η C : ℝ) (e : E) :
    HasDerivAt (fun t => stock A η C e W t x) (rateWork A η C e W H t x) t := by
  have hz : HasDerivAt (fun t => escalator A η C e t x)
      (C*escalator A η C e t x) t := by
    simp_rw [escalator_eq]
    convert (((hasDerivAt_id' t).const_mul C).exp.mul_const (cap A η e x)) using 1
    ring
  have ht := (((hasDerivAt_id' t).const_mul (-3*C)).exp).mul
    ((cube_over _).comp t (hw.sub hz))
  convert ht using 1
  · funext t; simp only [stock,Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
  simp only [Function.comp_apply,Pi.sub_apply]
  unfold rateWork weight over excess
  change (3*exp (-3*C*t))*(max (W t x-escalator A η C e t x) 0 ^ 2 *
    (H t x-C*W t x)) = _
  rcases le_total (W t x - escalator A η C e t x) 0 with hh|hh
  · simp only [max_eq_right hh]; ring
  · simp only [max_eq_left hh]; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stock_change (ht : 0 ≤ T)
    (hw : AbsolutelyContinuousOnInterval (fun t => W t x) 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (fun s => W s x) (H t x) t)
    (A η C : ℝ) (e : E) :
    (∫ t in Ioc (0:ℝ) T, rateWork A η C e W H t x) =
      stock A η C e W T x - stock A η C e W 0 x := by
  have hf := (stock_ac hw A η C e).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hf
  refine Eq.trans (integral_congr_ae ?_) hf
  exact hd.mono fun t h => (stock_rate h A η C e).deriv.symm

#print axioms escalator_eq
#print axioms stock_ac
#print axioms stock_rate
#print axioms stock_change

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

abbrev during (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
abbrev strip (T : ℝ) (E : Type*) [MeasureSpace E] :=
  (during T).prod (volume : Measure E)

theorem growing_pos (h : 0 < B) (C t : ℝ) : 0 < growing C t B := by
  unfold growing; positivity

theorem growing_le (h : 0 < B) (hc : 0 < C) (ht : 0 ≤ t) : B ≤ growing C t B :=
  le_mul_of_one_le_left h.le (Real.one_le_exp_iff.mpr (mul_nonneg hc.le ht))

theorem discount (hc : 0 < C) (ht : 0 ≤ t) : exp (-3*C*t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) ht

omit [Nontrivial E] in
theorem work_point (hu : Slice L M (W t)) (hp : |H t x| ≤ d)
    (hA : 0 < A) (hη : 0 < η) (hc : 0 < C) (ht : 0 ≤ t) (e : E) :
    ‖rateWork A η C e W H t x‖ ≤ (3*L*(d+C*L))* W t x := by
  have hw := hu.bounds x
  have hv : over (growing C t A) (growing C t η) e (W t) x ∈ Icc 0 (W t x) :=
    excess_mem hw.1 (plane_pos (growing_pos hA _ _) _ _).le (growing_pos hη _ _).le
  have hh : |H t x - C*W t x| ≤ d + C*L := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hc,abs_of_nonneg hw.1]
    exact add_le_add hp (mul_le_mul_of_nonneg_left hw.2 hc.le)
  have hk : weight (growing C t A) (growing C t η) e (W t) x ≤ L * W t x := by
    rw [weight,sq]
    exact mul_le_mul (hv.2.trans hw.2) hv.2 hv.1 hu.nn.1
  rw [rateWork,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 3*exp _ by positivity),
    abs_mul,abs_of_nonneg (show 0 ≤ weight _ _ _ _ _ from sq_nonneg _)]
  have hp' := (abs_nonneg _).trans hp
  have hL := hu.nn.1
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (discount hc ht) (show (0:ℝ) ≤ 3 by norm_num))
    (mul_le_mul hk hh (abs_nonneg _) (mul_nonneg hL hw.1))
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by norm_num))
  exact le_of_eq (by ring)

#print axioms growing_pos
#print axioms growing_le
#print axioms discount
#print axioms work_point

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

def defect (W : ℝ → E → ℝ) (Zw Jw : ℝ → E → E) (p : ℝ × E) :=
  ‖error (W p.1) (Zw p.1) (Jw p.1) p.2‖^2

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

structure Raw (L M : ℝ) (u : E → ℝ) : Prop where
  meas : Measurable u
  bounds : ∀ᵐ x ∂volume, u x ∈ Icc 0 L
  int : Integrable u
  mass : (∫ x, u x) ≤ M

omit [Nontrivial E] in
theorem Raw.stock_finite (h : Raw L M (U T)) (hA : 0 < A) (hη : 0 < η) (C : ℝ) (e : E) :
    Integrable (stock A η C e U T) := by
  have hw := h.meas
  apply (h.int.const_mul (exp (-3*C*T)*L^2)).mono'
  · unfold stock escalator cap plane; fun_prop
  filter_upwards [h.bounds] with x hx
  have hp : 0 ≤ escalator A η C e T x :=
    add_nonneg (plane_pos (growing_pos hA C T) e x).le (growing_pos hη C T).le
  have h₁ : max (U T x - escalator A η C e T x) 0 ≤ U T x :=
    max_le (sub_le_self _ hp) hx.1
  have hn : 0 ≤ max (U T x - escalator A η C e T x) 0 := le_max_right _ _
  rw [stock,Real.norm_of_nonneg (by positivity : 0 ≤ exp _ * _^3),
    pow_succ,← mul_assoc]
  apply mul_le_mul _ h₁ hn (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (h₁.trans hx.2) 2) (exp_pos _).le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stock_nn (A η C : ℝ) (e : E) (U : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ stock A η C e U t x :=
  mul_nonneg (exp_pos _).le (pow_nonneg (le_max_right _ _) _)

variable {seq : ℕ → ℝ → E → ℝ} {Bₙ : ℕ → ℝ}

#print axioms Raw.stock_finite
#print axioms stock_nn

end NonLocalLib.Application.E7Fifth.Viscous

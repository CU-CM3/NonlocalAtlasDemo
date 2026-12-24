module

public import NonLocalLib.Application.N9ProjectionSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Coordinate differentiation on the periodic cell

Du and Tian, arXiv:1805.08261v2 (2019), Corollary 8 on pp. 11–12.
https://arxiv.org/pdf/1805.08261v2

Use coordinate translations in the normalized torus. Differentiation
under the integral identifies the coefficients of actual smooth test
derivatives with the integer wavevectors in the physical variables.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology UnitAddTorus
open scoped ComplexConjugate ContDiff

local instance periodicHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

abbrev Test (d : ℕ) := C(Torus d, ℂ)
abbrev TestField (d : ℕ) := Fin d → Test d

def axis (j : Fin d) (s : ℝ) : Torus d :=
  fun i => if i = j then ((s / (2 * π) : ℝ) : UnitAddCircle) else 0

lemma axis_zero (j : Fin d) : axis j 0 = 0 := by
  funext i
  simp [axis]

/-- The periodic lift is smooth in the ordinary Euclidean sense. -/
def Smooth (φ : Test d) :=
  ContDiff ℝ ∞ (fun t : Fin d → ℝ => φ fun i => ((t i : ℝ) : UnitAddCircle))

/-- Classical first derivatives with respect to the 2π-periodic coordinates.
The normalized torus coordinate changes by s/(2π). -/
def Derivative (φ : Test d) (G : TestField d) : Prop :=
  ∀ j x s, HasDerivAt (fun t => φ (x + axis j t)) (G j (x + axis j s)) s

lemma monomial_smooth (k : Freq d) : Smooth (mFourier k) := by
  unfold Smooth
  simp only [mFourier,ContinuousMap.coe_mk,AddCircle.fourier_coe_apply]
  change ContDiff ℝ ∞ (fun t : Fin d → ℝ => ∏ j, Complex.exp
    (2 * π * Complex.I * (k j : ℂ) * Complex.ofRealCLM (t j) / (↑(1 : ℝ) : ℂ)))
  fun_prop

lemma monomial_shift (k : Freq d) (x y : Torus d) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

def slope (k : Freq d) (j : Fin d) : ℂ := Complex.I * (k j : ℂ)

lemma monomial_axis (k : Freq d) (j : Fin d) (s : ℝ) :
    mFourier k (axis j s) = Complex.exp (slope k j * s) := by
  rw [mFourier, ContinuousMap.coe_mk, Finset.prod_eq_single j]
  · simp only [axis,ite_true,AddCircle.fourier_coe_apply,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat,div_one,slope]
    congr 1
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    field_simp
  · intro i _ hi
    simp [axis,hi]
  · simp

lemma exp_slope (a : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a * t)) (Complex.exp (a * s) * a) s := by
  simpa using (((hasDerivAt_id' s).ofReal_comp).const_mul a).cexp

def testGrad (k : Freq d) : TestField d := fun j => slope k j • mFourier k

lemma monomial_derivative (k : Freq d) : Derivative (mFourier k) (testGrad k) := by
  intro j x s
  simp only [testGrad,smul_apply,smul_eq_mul,monomial_shift,monomial_axis]
  convert (exp_slope (slope k j) s).const_mul (mFourier k x) using 1
  ring

lemma shift_integral (φ : Test d) (k : Freq d) (j : Fin d) (s : ℝ) :
    (∫ x, mFourier (-k) x * φ (x + axis j s)) =
      Complex.exp (slope k j * s) * mFourierCoeff φ k := by
  unfold mFourierCoeff
  rw [← integral_add_right_eq_self (fun x => mFourier (-k) x • φ x) (axis j s), ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul,monomial_shift,monomial_axis,slope,Pi.neg_apply,Int.cast_neg]
  rw [show Complex.I * -(k j : ℂ) * s = -(Complex.I * (k j : ℂ) * s) by ring]
  rw [Complex.exp_neg]
  have h := Complex.exp_ne_zero (Complex.I * (k j : ℂ) * s)
  field_simp

lemma Derivative.coefficient {φ : Test d} {G : TestField d} (h : Derivative φ G)
    (j : Fin d) (k : Freq d) :
    mFourierCoeff (G j) k = slope k j * mFourierCoeff φ k := by
  let F (s : ℝ) (x : Torus d) := mFourier (-k) x * φ (x + axis j s)
  let D (s : ℝ) (x : Torus d) := mFourier (-k) x * G j (x + axis j s)
  have hc (s : ℝ) : Continuous (F s) := by unfold F; fun_prop
  have hd : Continuous (D 0) := by unfold D; fun_prop
  have hi : Integrable (F 0) := (hc 0).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb (s : ℝ) (x : Torus d) : ‖D s x‖ ≤ ‖G j‖ := by
    unfold D
    rw [norm_mul]
    have h₀ : ‖mFourier (-k) x‖ ≤ 1 := (mFourier (-k)).norm_coe_le_norm x |>.trans_eq
      mFourier_norm
    exact (mul_le_of_le_one_left (norm_nonneg _) h₀).trans ((G j).norm_coe_le_norm _)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => ‖G j‖)
    (x₀ := (0 : ℝ)) (show univ ∈ 𝓝 (0 : ℝ) from Filter.univ_mem)
    (Filter.Eventually.of_forall fun s => (hc s).aestronglyMeasurable) hi
    hd.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => hb s x) (integrable_const _)
    (Filter.Eventually.of_forall fun x s _ => (h j x s).const_mul (mFourier (-k) x))).2
  have heq : (fun s => ∫ x, F s x) =
      fun s : ℝ => Complex.exp (slope k j * s) * mFourierCoeff φ k :=
    funext fun s => shift_integral φ k j s
  rw [heq] at hdiff
  have hh := hdiff.unique ((exp_slope (slope k j) 0).mul_const (mFourierCoeff φ k))
  simpa only [D,axis_zero,add_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    one_mul,mFourierCoeff,smul_eq_mul] using hh

def testSignal (φ : Test d) : Signal d := φ.toLp 2 volume ℂ

def testField (G : TestField d) : VectorSignal d := fun j => testSignal (G j)

lemma testSignal_coeff (φ : Test d) (k : Freq d) :
    coeff (testSignal φ) k = mFourierCoeff φ k := mFourierCoeff_toLp φ k

lemma monomial_coeff (k l : Freq d) :
    mFourierCoeff (mFourier k) l = if l = k then 1 else 0 := by
  rw [← testSignal_coeff, coeff_inner]
  exact orthonormal_iff_ite.mp orthonormal_mFourier l k

lemma slope_formula (k : Freq d) (j : Fin d) :
    slope k j = Complex.I * radius k * direction k j := by
  by_cases hk : k = 0
  · simp [slope,hk,direction,radius]
  have hp := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (radius_lower hk)).ne'
  rw [slope,direction,Complex.ofReal_div,Complex.ofReal_intCast]
  field_simp

/-- The pressure gradient multiplier in (3.9), or the classical multiplier
for B(r) = r. This is an equality of integral Fourier coefficients of
physical L² fields. -/
def GradientTest (B : ℝ → ℝ) (φ : Test d) (g : VectorSignal d) : Prop :=
  ∀ k j, coeff (g j) k =
    Complex.I * B (radius k) * direction k j * mFourierCoeff φ k

lemma Derivative.classical {φ : Test d} {G : TestField d} (h : Derivative φ G) :
    GradientTest id φ (testField G) := by
  intro k j
  rw [testField, testSignal_coeff, h.coefficient, slope_formula]
  rfl

#print axioms monomial_smooth
#print axioms monomial_derivative
#print axioms Derivative.classical
#print axioms monomial_coeff

end NonLocalLib.Application.N9.LocalLimit

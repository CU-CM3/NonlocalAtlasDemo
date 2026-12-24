module

public import NonLocalLib.Application.P12BondLaw
public import NonLocalLib.Application.P12Increment
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P12.Cohesion

/-!
# P12 · Hölder estimates for the cohesive vector field

Separate the horizon factor from the unit-ball integrals. A bounded
second derivative and a Lipschitz bound on that derivative control
the four-point expression without differentiating the cutoff.
-/

variable {d : ℕ} {γ : ℝ} {k : Law d}

def alpha (γ : ℝ) := max 0 (1/2 - γ)

/-- A common bound for the uniform norm and the γ-Hölder seminorm. -/
structure Controls {E : Type*} [NormedAddCommGroup E] (γ A : ℝ)
    (f : Space d → E) : Prop where
  bound : ∀ x, ‖f x‖ ≤ A
  holder : ∀ x y, ‖f x - f y‖ ≤ A * ‖x-y‖ ^ γ

structure Smooth (k : Law d) (γ : ℝ) where
  radius : k.ε ≤ 1
  exponent : 0 < γ
  W : ℝ
  wpos : 0 ≤ W
  cutoff : ∀ x y, |k.ω x - k.ω y| ≤ W * ‖x-y‖ ^ γ
  C : ℝ
  cpos : 0 ≤ C
  L : ℝ
  lpos : 0 ≤ L
  second : ℝ → ℝ
  deriv : ∀ r, HasDerivAt k.D (second r) r
  cap : ∀ r, |second r| ≤ C
  lip : ∀ r s, |second r - second s| ≤ L * |r-s|
  support : ∀ᵐ ξ ∂k.μ, ‖ξ‖ ≤ 1
  first : Integrable (fun ξ => invRoot ξ ^ 2) k.μ
  third : Integrable (fun ξ => invRoot ξ ^ 3) k.μ

def thirdMoment (k : Law d) := ∫ ξ, invRoot ξ ^ 3 ∂k.μ

namespace Smooth

variable (s : Smooth k γ)

theorem dLip (r t : ℝ) : |k.D r - k.D t| ≤ s.C * |r-t| := by
  simp only [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q _ => (s.deriv q).hasDerivWithinAt)
    (fun q _ => by simpa only [Real.norm_eq_abs] using s.cap q)
    (mem_univ t) (mem_univ r)

include s in
theorem radius_bound : k.ε ^ γ * (Real.sqrt k.ε)⁻¹ ≤ (k.ε ^ alpha γ)⁻¹ := by
  have he := k.radius
  have h : k.ε ^ γ * k.ε ^ alpha γ ≤ Real.sqrt k.ε := by
    rw [← Real.rpow_add he, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge he s.radius
      (by unfold alpha; linarith only [le_max_right (0:ℝ) (1/2-γ)])
  field_simp
  exact h

include s in
theorem scale_bound : 1 ≤ (k.ε ^ alpha γ)⁻¹ :=
  one_le_inv₀ (Real.rpow_pos_of_pos k.radius _) |>.mpr
    (Real.rpow_le_one k.radius.le s.radius (le_max_left _ _))

theorem weightDiff (x y ξ : Space d) :
    |k.product x ξ - k.product y ξ| ≤ 2*s.W * ‖x-y‖^γ := by
  let z := k.offset ξ
  have e : k.product x ξ - k.product y ξ =
      (k.ω x - k.ω y) * k.ω (x+z) + k.ω y * (k.ω (x+z)-k.ω (y+z)) := by
    unfold z Law.product
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (k.unit (x+z)).1, abs_of_nonneg (k.unit y).1]
  have h := s.cutoff (x+z) (y+z)
  rw [add_sub_add_right_eq_sub] at h
  exact (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (k.unit _).2).trans (s.cutoff x y))
    ((mul_le_of_le_one_left (abs_nonneg _) (k.unit _).2).trans h)).trans_eq (by ring)

variable {u v : Space d → Space d} {A H : ℝ}

theorem site (h : Controls γ A u) (x y ξ : Space d) :
    |k.ext u x ξ - k.ext u y ξ| ≤ k.factor ξ * (2*A*‖x-y‖^γ) := by
  rw [Law.ext, Law.ext, ← mul_sub, ← inner_sub_right, sub_sub_sub_comm,
    abs_mul, abs_of_nonneg (k.factor_pos _)]
  refine mul_le_mul_of_nonneg_left ((projected _ _).trans ((norm_sub_le _ _).trans ?_))
    (k.factor_pos _)
  have j := h.holder (x+k.offset ξ) (y+k.offset ξ)
  rw [add_sub_add_right_eq_sub] at j
  exact (add_le_add j (h.holder x y)).trans_eq (by ring)

private theorem extensionSub (x ξ : Space d) :
    k.ext u x ξ - k.ext v x ξ = k.ext (u-v) x ξ := by
  simp only [Law.ext, Pi.sub_apply, ← mul_sub, ← inner_sub_right, sub_sub_sub_comm]

include s in
private theorem extensionDiff (hp : 0 ≤ H) (h : Controls γ H (u-v))
    (x ξ : Space d) (hξ : ‖ξ‖ ≤ 1) :
    |k.ext u x ξ - k.ext v x ξ| ≤ H * (k.ε ^ alpha γ)⁻¹ * invRoot ξ := by
  rw [extensionSub, Law.ext, abs_mul, abs_of_nonneg (k.factor_pos _)]
  have e := h.holder (x + k.offset ξ) x
  rw [add_sub_cancel_left, Law.offset, norm_smul, Real.norm_eq_abs, abs_of_pos k.radius,
    Real.mul_rpow k.radius.le (norm_nonneg _)] at e
  have g := Real.rpow_le_one (norm_nonneg _) hξ s.exponent.le
  have b := e.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (Real.rpow_nonneg k.radius.le _) g) hp)
  refine (mul_le_mul_of_nonneg_left ((projected _ _).trans b) (k.factor_pos ξ)).trans ?_
  calc
    _ = H * (k.ε^γ * (Real.sqrt k.ε)⁻¹) * invRoot ξ := by unfold Law.factor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.radius_bound hp)
      (by unfold invRoot; positivity)

def loss := 2*s.C + 4*s.C*s.W
def coeff (A : ℝ) := 2*s.L*A

theorem four (ha : 0 ≤ A) (hp : 0 ≤ H) (hu : Controls γ A u) (hv : Controls γ A v)
    (h : Controls γ H (u-v)) (x y ξ : Space d) (hξ : ‖ξ‖ ≤ 1) :
    |k.product x ξ * (k.D (k.ext u x ξ) - k.D (k.ext v x ξ)) -
      k.product y ξ * (k.D (k.ext u y ξ) - k.D (k.ext v y ξ))| ≤
    k.factor ξ * H * ‖x-y‖^γ *
      (s.loss + s.coeff A * (k.ε ^ alpha γ)⁻¹ * invRoot ξ) := by
  have pw (z : Space d) : |k.product z ξ| ≤ 1 := by
    rw [abs_of_nonneg (k.product_bound z ξ).1]
    exact (k.product_bound z ξ).2
  have hf := NonLocalLib.Application.P12Increment.fourPoint k.D s.second s.deriv s.cap s.lpos
    s.lip (pw x) (pw y) (k.ext u x ξ) (k.ext v x ξ) (k.ext u y ξ) (k.ext v y ξ)
  have e := site (k := k) h x y ξ
  rw [← extensionSub, ← extensionSub] at e
  have g := max_le (site (k := k) hu x y ξ) (site (k := k) hv x y ξ)
  have b := k.changeExt (u := u) (v := v) (fun z => h.bound z) y ξ
  have small := s.extensionDiff hp h y ξ hξ
  have hw := s.weightDiff x y ξ
  have cp := s.cpos
  have lp := s.lpos
  have wp := s.wpos
  have fp := k.factor_pos ξ
  refine hf.trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left e cp)
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hw cp) b (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left g lp) small (abs_nonneg _) (by positivity)))).trans_eq ?_
  unfold loss coeff
  ring

def density (A : ℝ) (ξ : Space d) :=
  s.loss * invRoot ξ^2 + (s.coeff A * (k.ε ^ alpha γ)⁻¹) * invRoot ξ^3

theorem densityInt (A : ℝ) : Integrable (s.density A) k.μ :=
  (s.first.const_mul _).add (s.third.const_mul _)

theorem density_integral (A : ℝ) :
    (∫ ξ, s.density A ξ ∂k.μ) =
      s.loss * k.firstMoment + (s.coeff A * (k.ε ^ alpha γ)⁻¹) * thirdMoment k := by
  unfold density
  rw [integral_add (s.first.const_mul _) (s.third.const_mul _), integral_const_mul,
    integral_const_mul]
  rfl

private theorem facSq (k : Law d) (ξ : Space d) :
    k.factor ξ ^ 2 = k.ε⁻¹ * invRoot ξ ^ 2 := by
  rw [Law.factor, mul_pow, inv_pow, Real.sq_sqrt k.radius.le]

theorem fourTerm (ha : 0 ≤ A) (hp : 0 ≤ H) (hu : Controls γ A u) (hv : Controls γ A v)
    (h : Controls γ H (u-v)) (x y ξ : Space d) (hξ : ‖ξ‖ ≤ 1) :
    ‖(k.integrand u x ξ - k.integrand v x ξ) - (k.integrand u y ξ - k.integrand v y ξ)‖ ≤
    (k.ε⁻¹ * H * ‖x-y‖^γ) * s.density A ξ := by
  simp only [Law.integrand, ← sub_smul, ← mul_sub]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (k.factor_pos ξ)]
  have b := s.four ha hp hu hv h x y ξ hξ
  refine (mul_le_of_le_one_right (mul_nonneg (k.factor_pos ξ) (abs_nonneg _)) (unit_le ξ)).trans ?_
  refine (mul_le_mul_of_nonneg_left b (k.factor_pos ξ)).trans_eq ?_
  simp only [mul_assoc]
  rw [← mul_assoc (k.factor ξ), ← sq, facSq]
  unfold density
  ring

def Dconstant (A : ℝ) :=
  2 * (s.loss * k.firstMoment + s.coeff A * thirdMoment k) / k.ε ^ (2 + alpha γ)

private theorem scaling (A : ℝ) :
    (2 / k.ε) * k.ε⁻¹ * (s.loss * k.firstMoment +
      (s.coeff A * (k.ε ^ alpha γ)⁻¹) * thirdMoment k) ≤ s.Dconstant A := by
  have cp := s.cpos
  have wp := s.wpos
  have pe := k.radius
  have jp : 0 ≤ k.firstMoment := integral_nonneg fun _ => sq_nonneg _
  have h : 0 ≤ s.loss * k.firstMoment := by unfold loss; positivity
  have h' := le_mul_of_one_le_right h s.scale_bound
  refine (mul_le_mul_of_nonneg_left (add_le_add h' le_rfl)
    (by positivity : 0 ≤ (2 / k.ε) * k.ε⁻¹)).trans_eq ?_
  rw [Dconstant, Real.rpow_add pe, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem uniform (ha : 0 ≤ A) (hp : 0 ≤ H)
    (hu : Measurable u) (hv : Measurable v) (h : Controls γ H (u-v)) (x : Space d) :
    ‖k.force u x - k.force v x‖ ≤ s.Dconstant A * H := by
  have he := k.radius
  have cp := s.cpos
  have wp := s.wpos
  have lp := s.lpos
  have jp : 0 ≤ k.firstMoment := integral_nonneg fun _ => sq_nonneg _
  have p : 0 ≤ thirdMoment k := integral_nonneg fun _ => by unfold invRoot; positivity
  have g : k.stability s.C ≤ (2 / k.ε) * k.ε⁻¹ * (s.loss * k.firstMoment +
      (s.coeff A * (k.ε ^ alpha γ)⁻¹) * thirdMoment k) := by
    have t : 2*s.C*k.firstMoment ≤ s.loss * k.firstMoment := by
      apply mul_le_mul_of_nonneg_right _ jp
      unfold loss
      exact le_add_of_nonneg_right (by positivity)
    have b : 0 ≤ (s.coeff A * (k.ε ^ alpha γ)⁻¹) * thirdMoment k := by
      unfold coeff
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg t b)
      (by positivity : 0 ≤ 2/k.ε*k.ε⁻¹))
    unfold Law.stability
    exact le_of_eq (by field_simp; ring)
  exact (k.changeForce s.first s.cpos s.dLip hu hv (fun z => h.bound z) x).trans
    (mul_le_mul_of_nonneg_right (g.trans (s.scaling A)) hp)

theorem difference (ha : 0 ≤ A) (hp : 0 ≤ H)
    (mu : Measurable u) (mv : Measurable v) (hu : Controls γ A u) (hv : Controls γ A v)
    (h : Controls γ H (u-v)) (x y : Space d) :
    ‖(k.force u x - k.force v x) - (k.force u y - k.force v y)‖ ≤
      s.Dconstant A * H * ‖x-y‖ ^ γ := by
  have he := k.radius
  have ix := (k.termInt mu x).sub (k.termInt mv x)
  have iy := (k.termInt mu y).sub (k.termInt mv y)
  have bound :
      (∫ ξ, ‖(k.integrand u x ξ - k.integrand v x ξ) -
        (k.integrand u y ξ - k.integrand v y ξ)‖ ∂k.μ) ≤
      ∫ ξ, (k.ε⁻¹ * H * ‖x-y‖^γ) * s.density A ξ ∂k.μ := by
    apply integral_mono_ae (ix.sub iy).norm ((s.densityInt A).const_mul _)
    filter_upwards [s.support] with ξ hξ
    exact s.fourTerm ha hp hu hv h x y ξ hξ
  simp only [Law.force, ← smul_sub]
  rw [← integral_sub (k.termInt mu x) (k.termInt mv x),
    ← integral_sub (k.termInt mu y) (k.termInt mv y)]
  have jx : Integrable (fun ξ => k.integrand u x ξ - k.integrand v x ξ) k.μ := ix
  have jy : Integrable (fun ξ => k.integrand u y ξ - k.integrand v y ξ) k.μ := iy
  rw [← integral_sub jx jy, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2/k.ε)]
  rw [integral_const_mul, s.density_integral] at bound
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans bound)
    (by positivity : 0 ≤ 2/k.ε)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.scaling A) hp) (by positivity))

/-- Changing the cutoff costs a first derivative. Changing the
displacement inside a single extension costs a second derivative. -/
private theorem growthTerm (hu : Controls γ A u) (x y ξ : Space d) :
    ‖k.integrand u x ξ - k.integrand u y ξ‖ ≤
      ‖x-y‖ ^ γ * (2*s.W*k.C * k.factor ξ + 2*s.C*A * k.factor ξ ^ 2) := by
  let a := k.ext u x ξ
  let b := k.ext u y ξ
  let p := k.product x ξ
  let q := k.product y ξ
  have g : |p*k.D a - q*k.D b| ≤
      2*s.W*‖x-y‖^γ * k.C + s.C*(k.factor ξ*(2*A*‖x-y‖^γ)) := by
    rw [show p*k.D a - q*k.D b = (p-q)*k.D a + q*(k.D a-k.D b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q from (k.product_bound _ _).1)]
    have hw := s.wpos
    exact add_le_add (mul_le_mul (s.weightDiff x y ξ) (k.bound a) (abs_nonneg _) (by positivity))
      ((mul_le_of_le_one_left (abs_nonneg _) (k.product_bound _ _).2).trans
        ((s.dLip _ _).trans (mul_le_mul_of_nonneg_left (site hu x y ξ) s.cpos)))
  rw [Law.integrand, Law.integrand, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (k.factor_pos ξ)]
  refine (mul_le_of_le_one_right (mul_nonneg (k.factor_pos ξ) (abs_nonneg _)) (unit_le ξ)).trans ?_
  exact (mul_le_mul_of_nonneg_left g (k.factor_pos ξ)).trans_eq (by ring)

def growth (A : ℝ) :=
  2 * (k.C*(1+2*s.W)*k.halfMoment + 2*s.C*A*k.firstMoment) / k.ε^2

include s in
private theorem root_bound : (Real.sqrt k.ε)⁻¹ ≤ k.ε⁻¹ := by
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr k.radius) k.radius).mpr
    (Real.le_sqrt_of_sq_le (by nlinarith [k.radius, s.radius]))

theorem forceGrowth (ha : 0 ≤ A) (mu : Measurable u) (hu : Controls γ A u) :
    Controls γ (s.growth A) (k.force u) := by
  have cp := s.cpos
  have wp := s.wpos
  have pe := k.radius
  have fp := k.pos
  have hp := k.half_pos
  have jp : 0 ≤ k.firstMoment := integral_nonneg fun _ => sq_nonneg _
  have e : s.growth A = 2/k.ε *
      (k.C*(1+2*s.W)*(k.ε⁻¹*k.halfMoment) + 2*s.C*A*(k.ε⁻¹*k.firstMoment)) := by
    unfold growth
    field_simp
  constructor
  · intro x
    refine (k.force_bound u x).trans ?_
    rw [e]
    have b : k.C * (Real.sqrt k.ε)⁻¹ ≤ k.C*(1+2*s.W)*k.ε⁻¹ :=
      mul_le_mul (le_mul_of_one_le_right fp (by linarith)) s.root_bound (by positivity)
        (by positivity)
    have j := mul_le_mul_of_nonneg_right b hp
    have l : k.C * ((Real.sqrt k.ε)⁻¹ * k.halfMoment) ≤
        k.C*(1+2*s.W)*(k.ε⁻¹*k.halfMoment) + 2*s.C*A*(k.ε⁻¹*k.firstMoment) := by
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      simpa only [mul_assoc] using j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/k.ε))
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)
  intro x y
  have i := k.factorInt.const_mul (2*s.W*k.C)
  have j := (k.squareInt s.first).const_mul (2*s.C*A)
  have m : Integrable (fun ξ => 2*s.W*k.C*k.factor ξ + 2*s.C*A*k.factor ξ^2) k.μ := i.add j
  have h := norm_integral_le_of_norm_le (m.const_mul (‖x-y‖^γ))
    (.of_forall (s.growthTerm hu x y))
  rw [integral_const_mul, integral_add i j, integral_const_mul, integral_const_mul,
    k.facEq, k.factorSq] at h
  rw [Law.force, Law.force, ← smul_sub, ← integral_sub (k.termInt mu x) (k.termInt mu y),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2/k.ε), e]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/k.ε)).trans ?_
  rw [mul_right_comm (2/k.ε) _ (‖x-y‖^γ), mul_assoc (2/k.ε)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  have b : 2*s.W*k.C ≤ k.C*(1+2*s.W) := by linarith only [fp]
  exact mul_le_mul b (mul_le_mul_of_nonneg_right s.root_bound hp)
    (by positivity) (by positivity)

end Smooth

def system (k : Law d) (b u v : Space d → Space d) (x : Space d) :=
  (v x, k.force u x + b x)

private theorem pairBound {U V : ℝ} {f g : Space d → Space d}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (a : Controls γ U f) (b : Controls γ V g) :
    Controls γ (U+V) (fun x => (f x, g x)) := by
  constructor
  · intro x
    rw [Prod.norm_def]
    exact max_le ((a.bound x).trans (le_add_of_nonneg_right hv))
      ((b.bound x).trans (le_add_of_nonneg_left hu))
  intro x y
  rw [Prod.norm_def, add_mul]
  exact max_le ((a.holder x y).trans (le_add_of_nonneg_right (by positivity)))
    ((b.holder x y).trans (le_add_of_nonneg_left (by positivity)))

-- claim: P12-t1@2
/-- Theorem 1, repaired profile assumptions. The Lipschitz coefficient
uses the common displacement bound A. Both components vanish where
the cutoff, velocity and load do. The coefficient in the growth bound
is affine in A. -/
theorem vectorField {u v p q b : Space d → Space d} {A B H : ℝ}
    (s : Smooth k γ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (mu : Measurable u) (mv : Measurable v)
    (cu : Controls γ A u) (cv : Controls γ A v) (cp : Controls γ A p)
    (cb : Controls γ B b) (du : Controls γ H (u-v)) (dp : Controls γ H (p-q)) :
    Controls γ ((1 + s.Dconstant A)*H) (system k b u p - system k b v q) ∧
    Controls γ (A + (s.growth A + B)) (system k b u p) ∧
    (∀ x, k.ω x = 0 → p x = 0 → b x = 0 → system k b u p x = 0) := by
  have pe := k.radius
  have cp' := s.cpos
  have wp := s.wpos
  have lp := s.lpos
  have kp := k.pos
  have hp := k.half_pos
  have jp : 0 ≤ k.firstMoment := integral_nonneg fun _ => sq_nonneg _
  have tp : 0 ≤ thirdMoment k := integral_nonneg fun _ => by unfold invRoot; positivity
  have d0 : 0 ≤ s.Dconstant A := by
    unfold Smooth.Dconstant Smooth.loss Smooth.coeff
    positivity
  have g0 : 0 ≤ s.growth A := by unfold Smooth.growth; positivity
  refine ⟨?_, ?_, ?_⟩
  · have bnd : Controls γ (s.Dconstant A * H) (k.force u - k.force v) :=
      ⟨s.uniform ha hh mu mv du, s.difference ha hh mu mv cu cv du⟩
    have eq : system k b u p - system k b v q =
        fun x => ((p-q) x, (k.force u - k.force v) x) := by
      funext x
      simp [system, Pi.sub_apply, Prod.mk_sub_mk]
    rw [eq, add_mul, one_mul]
    exact pairBound hh (by positivity) dp bnd
  · have f := s.forceGrowth ha mu cu
    have a : Controls γ (s.growth A + B) (fun x => k.force u x + b x) := by
      constructor
      · exact fun x => (norm_add_le _ _).trans (add_le_add (f.bound x) (cb.bound x))
      intro x y
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (f.holder x y) (cb.holder x y))
    exact pairBound ha (add_nonneg g0 hb) cp a
  intro x hx hp hb
  have e : k.integrand u x = 0 := by
    funext ξ
    simp [Law.integrand, Law.product, hx]
  simp [system, Law.force, e, hp, hb]

#print axioms vectorField

end NonLocalLib.Application.P12.Cohesion

end

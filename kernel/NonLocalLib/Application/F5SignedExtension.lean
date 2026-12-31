module

public import NonLocalLib.Application.F5MeasureLimits
public import NonLocalLib.Application.F5SharpComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, the signed Poisson energy and its scaling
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

variable {a b M : ℝ}

/-- The convolution in Section 7 with mass-one Poisson kernel,
applied to the signed indicator χ_E − χ_{Eᶜ}. -/
def signedLift (s : ℝ) (E : Set X) (p : Z) :=
  (∫ y, poissonAt s p.2 (y-p.1) * (bit E y - bit Eᶜ y)) / liftMass n s

theorem signedLift_ae (s : ℝ) (h : E =ᵐ[vol] D) : signedLift s E = signedLift s D := by
  funext p
  unfold signedLift
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y hy
  change y ∈ E ↔ y ∈ D at hy
  simp only [bit,mem_compl_iff,hy]

theorem poisson_normalized [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    (∫ y, poissonAt s t (y-x) / liftMass n s) = 1 := by
  rw [integral_div,poisson_mass x s ht,div_self (show 0 < liftMass n s from liftWeight_mass hs).ne']

theorem signedLift_formula [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    {p : Z} (ht : 0 < p.2) :
    signedLift s E p = (2 / liftMass n s) * extensionAt s E p.1 p.2 - 1 := by
  let f := fun y => poissonAt s p.2 (y-p.1)
  have h := poisson_int hs ht p.1
  have heq : (fun y => f y * (bit E y - bit Eᶜ y)) =
      fun y => 2 * E.indicator f y - f y := by
    funext y
    by_cases hy : y ∈ E <;> simp [bit,indicator,hy]
    ring
  change (∫ y, f y * (bit E y - bit Eᶜ y)) / liftMass n s = _
  rw [heq,integral_sub ((h.indicator he).const_mul 2) h,integral_const_mul,
    integral_indicator he]
  dsimp only [f,extensionAt]
  rw [poisson_mass _ s ht,sub_div,div_self (show 0 < liftMass n s from liftWeight_mass hs).ne']
  ring

theorem signedLift_jet [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    {p : Z} (ht : 0 < p.2) :
    HasFDerivAt (signedLift s E)
      ((2 / liftMass n s) • vectorForm (gradX s E p.1 p.2) (gradT s E p.1 p.2)) p := by
  apply (((lift_jet hs ht E).const_mul (2/liftMass n s)).sub_const 1).congr_of_eventuallyEq
  exact (continuousAt_snd.eventually (lt_mem_nhds ht)).mono
    fun _ hz => signedLift_formula hs he hz

#print axioms signedLift_ae
#print axioms poisson_normalized
#print axioms signedLift_formula
#print axioms signedLift_jet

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

variable {a b M : ℝ}

/-- Sum of the squares of the n horizontal derivatives and of the
height derivative. The product space itself uses the max norm. -/
def coordinateSize (U : Z → ℝ) (p : Z) :=
  (∑ i : Fin n, (fderiv ℝ U p (EuclideanSpace.single i 1,0))^2) +
    (fderiv ℝ U p (0,1))^2

theorem coordinate_size [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    {p : Z} (ht : 0 < p.2) :
    coordinateSize (signedLift s E) p =
      (2/liftMass n s)^2 * gradientSize s E p.1 p.2 := by
  let c := 2/liftMass n s
  have hv (v : Z) : fderiv ℝ (signedLift s E) p v =
      c * (⟪gradX s E p.1 p.2,v.1⟫ + gradT s E p.1 p.2*v.2) := by
    rw [(signedLift_jet hs he ht).fderiv]
    rfl
  unfold coordinateSize gradientSize
  rw [EuclideanSpace.norm_sq_eq,mul_add,Finset.mul_sum]
  simp only [hv,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,mul_zero,
    one_mul,add_zero,inner_zero_right,mul_one,zero_add,Real.norm_eq_abs,sq_abs,mul_pow]
  rfl

def halfEnergy (s : ℝ) (E : Set X) (r : ℝ) (p : Z) :=
  if 0 < p.2 ∧ shell p < r then
    p.2^(1-s) * coordinateSize (signedLift s E) p else 0

/-- The functional Φ in Section 8, with a = 1−s. -/
def phi (s : ℝ) (E : Set X) (r : ℝ) :=
  r^(1-(n:ℝ)-(1-s)) * ∫ p, halfEnergy s E r p ∂πx

theorem half_energy_formula [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (r : ℝ) (p : Z) : halfEnergy s E r p =
      (2/liftMass n s)^2 *
      (if 0 < p.2 ∧ shell p < r then weightDensity s E p.1 p.2 else 0) := by
  rw [halfEnergy]
  split
  next h => rw [coordinate_size hs he h.1,weightDensity,mul_left_comm]
  rw [mul_zero]

theorem phi_formula [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (hr : 0 < r) :
    phi s E r = (2/liftMass n s)^2 * (openMass s E r / r^(dimWeight n s)) := by
  rw [phi,show 1-(n:ℝ)-(1-s) = -dimWeight n s by unfold dimWeight; ring,
    Real.rpow_neg hr.le]
  simp_rw [half_energy_formula hs he]
  rw [integral_const_mul,openMass,div_eq_mul_inv]
  ring

#print axioms coordinate_size
#print axioms half_energy_formula
#print axioms phi_formula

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

variable {a b M : ℝ}

/-- Physical scaling of the unnormalized energy on open half-balls. -/
theorem open_scale [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (hr : 0 < r) (R : ℝ) :
    openMass s E (r*R) = r^(dimWeight n s) * openMass s (r⁻¹ • E) R := by
  let U := fun (D : Set X) (a : ℝ) (p : Z) => if 0 < p.2 ∧ shell p < a then
    weightDensity s D p.1 p.2 else 0
  have h (p : Z) : r^(1-s) * U (r⁻¹ • E) R p = r^2 * U E (r*R) (r • p) := by
    have h₁ : (0 < (r • p).2 ∧ shell (r • p) < r*R) ↔ 0 < p.2 ∧ shell p < R := by
      rw [shell_scales p hr.le]
      exact and_congr (mul_pos_iff_of_pos_left hr) (mul_lt_mul_iff_right₀ hr)
    dsimp only [U]
    by_cases h₂ : 0 < p.2 ∧ shell p < R
    · rw [ite_eq_left h₂,ite_eq_left (h₁.mpr h₂)]
      change r^(1-s) * weightDensity s (r⁻¹ • E) p.1 p.2 =
        r^2 * weightDensity s E (r • p.1) (r*p.2)
      rw [weightDensity,weightDensity,scale_gradient hs he hr h₂.1,Real.mul_rpow hr.le h₂.1.le]
      ring
    simp only [ite_eq_right h₂,ite_eq_right (mt h₁.mp h₂),mul_zero]
  have hz := integral_congr_ae (μ:=πx) (ae_of_all _ h)
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_smul πx (U E (r*R)) r,
    show Module.finrank ℝ Z = n+1 by simp [Space],abs_of_pos (by positivity),
    smul_eq_mul,pow_succ] at hz
  change (∫ p, U E (r*R) p ∂πx) = r^(dimWeight n s) * (∫ p, U (r⁻¹ • E) R p ∂πx)
  have hh := jacobi_power hr s n
  field_simp at hz
  apply mul_left_cancel₀ hr.ne'
  rw [← mul_assoc r,mul_comm r (r^(dimWeight n s)),← hh]
  rw [one_div] at hz
  apply mul_left_cancel₀ hr.ne'
  linear_combination -hz

theorem phi_scale [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hr : 0 < r) (hR : 0 < R) :
    phi s (r • E) (r*R) = phi s E R := by
  rw [phi_formula hs (measurable_dilate hr he) (mul_pos hr hR),phi_formula hs he hR,
    open_scale hs (measurable_dilate hr he) hr,inv_smul_smul₀ hr.ne',
    Real.mul_rpow hr.le hR.le,mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne']

#print axioms open_scale
#print axioms phi_scale

end NonLocalLib.Application.F5.Reduction

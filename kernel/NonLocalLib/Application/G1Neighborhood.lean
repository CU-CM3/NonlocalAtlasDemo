module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G1 · Yaroslavsky averaging at vanishing radius-to-bandwidth ratio

Buades, Coll and Morel (2005), pp. 501–502. Pair opposite points of
the neighborhood before taking a limit. The strict derivative at zero
of t exp(−t²) allows the odd first-order terms to cancel without any
additional relation between the two shrinking scales.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1Neighborhood
open MeasureTheory Filter Topology Real
open scoped ENNReal

def W (x : ℝ) := exp (-(x^2))
def F (x : ℝ) := x * W x
def slope (p : ℝ × ℝ) := if p.1 = p.2 then 1 else (F p.1 - F p.2)/(p.1 - p.2)

theorem split_pair (x y : ℝ) : F x - F y = slope (x,y) * (x-y) := by
  unfold slope
  by_cases h : x = y
  · simp [h]
  simp only [h, ite_false, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem slope_cont : ContinuousAt slope (0,0) := by
  have d : HasStrictDerivAt F 1 0 := by
    have i := hasStrictDerivAt_id (0:ℝ)
    simpa [F, W, id] using! i.mul (i.pow 2).neg.exp
  rw [Metric.continuousAt_iff]
  intro ε he
  have localEst := d.hasStrictFDerivAt.isLittleO.def (half_pos he)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp localEst
  refine ⟨δ,hd,?_⟩
  rintro ⟨x,y⟩ hxy
  have est : |F x - F y - (x-y)| ≤ ε/2*|x-y| := by
    simpa [Real.norm_eq_abs] using hδ (show (x,y) ∈ Metric.ball (0,0) δ from hxy)
  by_cases eq : x = y
  · simpa [slope, eq] using he
  have z : x-y ≠ 0 := sub_ne_zero.mpr eq
  simp only [slope, eq, ite_false, ite_true, Real.dist_eq]
  rw [div_sub_one z, abs_div, div_lt_iff₀ (abs_pos.mpr z)]
  exact est.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (abs_pos.mpr z))

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]

/-- The integration variables run over half of a symmetric window.
U(t,z) is the intensity at the offset t times the direction z.
L and Q are the first and second Taylor terms in that direction. -/
structure Jet (ν : Measure Z) (U : ℝ → Z → ℝ) (c : ℝ) (L Q : Z → ℝ) : Prop where
  meas : ∀ t, Measurable (U t)
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ᵐ z ∂ν, |L z| ≤ M ∧ |Q z| ≤ M
  peano : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ →
    ∀ᵐ z ∂ν, |U t z - c - t * L z - t^2 * Q z| ≤ ε * t^2

def pair (U : ℝ → Z → ℝ) (c r h : ℝ) (z : Z) :=
  ((U r z - c)/h, -(U (-r) z - c)/h)

def second (U : ℝ → Z → ℝ) (c r : ℝ) (z : Z) :=
  ((U r z - c) + (U (-r) z - c))/r^2

def denominator (U : ℝ → Z → ℝ) (c r h : ℝ) (z : Z) :=
  W (pair U c r h z).1 + W (pair U c r h z).2

/-- The sum of the two weighted intensity increments divided by r².
The secant representation is equivalent by split. -/
def paired (U : ℝ → Z → ℝ) (c r h : ℝ) (z : Z) :=
  slope (pair U c r h z) * second U c r z

def increment (x h : ℝ) := x * W (x/h)

def residual (ν : Measure Z) (U : ℝ → Z → ℝ) (c r h : ℝ) :=
  -(∫ z, increment (U r z - c) h + increment (U (-r) z - c) h ∂ν) /
    (∫ z, denominator U c r h z ∂ν)

omit [MeasurableSpace Z] in
theorem paired_eq (U : ℝ → Z → ℝ) (c r h : ℝ) (hh : h ≠ 0) (z : Z) :
    paired U c r h z = (increment (U r z - c) h + increment (U (-r) z - c) h)/r^2 := by
  let x := (U r z - c)/h
  let y := -(U (-r) z - c)/h
  have H : h * (F x - F y) = increment (U r z - c) h + increment (U (-r) z - c) h := by
    unfold F increment W x y
    rw [neg_div, neg_sq]
    field_simp
    ring
  rw [← H,split_pair]
  unfold paired second pair x y
  rw [show (U r z - c)/h - -(U (-r) z - c)/h =
      ((U r z-c) + (U (-r) z-c))/h by ring]
  rw [← mul_assoc, mul_comm h, mul_assoc, mul_div_cancel₀ _ hh]
  ring

theorem integral_limit {A : ℕ → Z → ℝ} {B : Z → ℝ}
    (am : ∀ n, Measurable (A n)) (bi : Integrable B ν)
    (e : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ z ∂ν, |A n z - B z| ≤ ε) :
    Tendsto (fun n => ∫ z, A n z ∂ν) atTop (𝓝 (∫ z, B z ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := ν.real Set.univ
  have hM : 0 ≤ M := measureReal_nonneg
  have hp : 0 < M+1 := by positivity
  let η := ε/(M+1)
  filter_upwards [e η (by unfold η; positivity)] with n hn
  have bd : ∀ᵐ z ∂ν, ‖A n z - B z‖ ≤ η := by simpa only [Real.norm_eq_abs] using hn
  have d : Integrable (fun z => A n z - B z) ν :=
    (integrable_const η).mono' ((am n).aestronglyMeasurable.sub bi.aestronglyMeasurable) bd
  have ai : Integrable (A n) ν := by
    simpa only [Pi.add_def, sub_add_cancel] using d.add bi
  rw [dist_eq_norm, ← integral_sub ai bi]
  apply lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae d.norm (integrable_const η) bd))
  rw [integral_const, smul_eq_mul]
  change M * (ε/(M+1)) < ε
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  linarith

variable {U : ℝ → Z → ℝ} {L Q : Z → ℝ} {c : ℝ} {r h : ℕ → ℝ}

omit [IsFiniteMeasure ν] in
theorem Jet.second_limit (J : Jet ν U c L Q) (hr : ∀ n, 0 < r n)
    (r0 : Tendsto r atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂ν, |second U c (r n) z - 2*Q z| ≤ ε := by
  obtain ⟨δ,hd,H⟩ := J.peano (ε/2) (half_pos he)
  filter_upwards [r0.eventually (gt_mem_nhds hd)] with n rn
  have hn := hr n
  filter_upwards [H (r n) (by rwa [abs_of_pos hn]), H (-r n) (by rwa [abs_neg,abs_of_pos hn])]
    with z plus minus
  unfold second
  rw [div_sub' (sq_pos_of_pos hn).ne', abs_div, abs_of_nonneg (sq_nonneg (r n)),
    div_le_iff₀ (sq_pos_of_pos hn), abs_le]
  obtain ⟨l,u⟩ := abs_le.mp plus
  obtain ⟨l',u'⟩ := abs_le.mp minus
  constructor <;> linarith

omit [IsFiniteMeasure ν] in
theorem Jet.pair_limit (J : Jet ν U c L Q) (hr : ∀ n, 0 < r n)
    (hh : ∀ n, 0 < h n) (r0 : Tendsto r atTop (𝓝 0))
    (ratio : Tendsto (fun n => r n / h n) atTop (𝓝 0))
    (P : ℝ × ℝ → Prop) (near : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), P p) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂ν, P (pair U c (r n) (h n) z) := by
  obtain ⟨M,m0,mb⟩ := J.bounded
  obtain ⟨δ,d0,H⟩ := J.peano 1 one_pos
  obtain ⟨ε,e0,E⟩ := Metric.mem_nhds_iff.mp near
  have small : Tendsto (fun n => r n/h n * (2*M+1)) atTop (𝓝 0) := by
    simpa using ratio.mul_const (2*M+1)
  filter_upwards [r0.eventually (gt_mem_nhds d0),r0.eventually (gt_mem_nhds one_pos),
    small.eventually (gt_mem_nhds e0)] with n rn r1 sm
  have hn := hr n
  filter_upwards [mb,H (r n) (by rwa [abs_of_pos hn]), H (-r n) (by rwa [abs_neg,abs_of_pos hn])]
    with z m plus minus
  have major (t : ℝ) (ht : |t| = r n)
      (hd : |U t z - c - t*L z - t^2*Q z| ≤ 1*t^2) :
      |(U t z - c)/h n| < ε := by
    have lin : |t * L z| ≤ r n * M := by
      rw [abs_mul,ht]; exact mul_le_mul_of_nonneg_left m.1 hn.le
    have sqle : t^2 ≤ r n := by rw [← sq_abs,ht]; nlinarith
    have quad : |t^2*Q z| ≤ r n * M := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul sqle m.2 (abs_nonneg _) hn.le
    apply lt_of_le_of_lt _ sm
    rw [abs_div,abs_of_pos (hh n),div_mul_eq_mul_div,div_le_div_iff_of_pos_right (hh n),abs_le]
    have l := abs_le.mp lin
    have q := abs_le.mp quad
    have d := abs_le.mp hd
    constructor <;> linarith
  apply E
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simp only [pair,sub_zero,neg_div,abs_neg]
  exact ⟨major _ (abs_of_pos hn) plus, major _ (by rw [abs_neg,abs_of_pos hn]) minus⟩

theorem Jet.residual_limit (J : Jet ν U c L Q) (μpos : 0 < ν.real Set.univ)
    (qi : Integrable Q ν) (hr : ∀ n, 0 < r n) (hh : ∀ n, 0 < h n)
    (r0 : Tendsto r atTop (𝓝 0)) (ratio : Tendsto (fun n => r n / h n) atTop (𝓝 0)) :
    Tendsto (fun n => residual ν U c (r n) (h n) / (r n)^2)
      atTop (𝓝 (-((∫ z, Q z ∂ν) / ν.real Set.univ))) := by
  have m := J.meas
  have den : Tendsto (fun n => ∫ z, denominator U c (r n) (h n) z ∂ν)
      atTop (𝓝 (∫ _ : Z, (2:ℝ) ∂ν)) := by
    apply integral_limit _ (integrable_const 2)
    · intro ε he
      apply J.pair_limit hr hh r0 ratio (fun p => |W p.1 + W p.2 - 2| ≤ ε)
      have limit : Tendsto (fun p : ℝ × ℝ => |W p.1 + W p.2 - 2|) (𝓝 (0,0)) (𝓝 0) := by
        have fc : Continuous (fun p : ℝ × ℝ => |W p.1 + W p.2 - 2|) := by unfold W; fun_prop
        simpa [W,show (1:ℝ)+1-2=0 by norm_num] using fc.tendsto (0,0)
      exact (limit.eventually (gt_mem_nhds he)).mono (fun _ z => z.le)
    · intro n
      unfold denominator pair W
      fun_prop
  have num : Tendsto (fun n => ∫ z, paired U c (r n) (h n) z ∂ν)
      atTop (𝓝 (∫ z, 2 * Q z ∂ν)) := by
    apply integral_limit _ (qi.const_mul 2)
    · intro ε he
      obtain ⟨M,m0,mb⟩ := J.bounded
      let d := ε/2/(2*M+1)
      have dp : 0 < d := by unfold d; positivity
      have near : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), |slope p - 1| ≤ d := by
        have lim : Tendsto slope (𝓝 (0,0)) (𝓝 1) := by
          simpa only [ContinuousAt, slope,ite_true] using slope_cont
        filter_upwards [lim.eventually (Metric.ball_mem_nhds 1 dp)] with p hp
        rw [Real.dist_eq] at hp
        exact hp.le
      filter_upwards [J.second_limit hr r0 (ε/2) (half_pos he),
        J.second_limit hr r0 1 one_pos, J.pair_limit hr hh r0 ratio _ near] with n err bd ps
      filter_upwards [err,bd,ps,mb] with z e b hsl mz
      let x := second U c (r n) z
      have xx : |x| ≤ 2*M+1 := by
        change |x - 2 * Q z| ≤ 1 at b
        rw [abs_le] at b ⊢
        have q := abs_le.mp mz.2
        constructor <;> linarith
      have prod : |(slope (pair U c (r n) (h n) z)-1) * x| ≤ ε/2 := by
        rw [abs_mul]
        apply le_trans (mul_le_mul hsl xx (abs_nonneg _) dp.le)
        unfold d
        rw [div_mul_cancel₀ _ (by positivity : 2*M+1 ≠ 0)]
      change |slope (pair U c (r n) (h n) z) * x - 2 * Q z| ≤ ε
      change |x-2*Q z| ≤ ε/2 at e
      rw [abs_le] at e prod ⊢
      constructor <;> linarith
    · intro n
      have rep := funext (paired_eq U c (r n) (h n) (hh n).ne')
      rw [rep]
      unfold increment W
      fun_prop
  rw [integral_const_mul] at num
  rw [integral_const,smul_eq_mul] at den
  have H := num.neg.div den (by positivity)
  rw [show -(2 * ∫ z, Q z ∂ν) / (ν.real Set.univ * 2) =
    -((∫ z, Q z ∂ν) / ν.real Set.univ) by ring] at H
  refine H.congr (fun n => ?_)
  rw [Pi.div_apply,funext (paired_eq U c (r n) (h n) (hh n).ne'), integral_div]
  unfold residual
  ring

abbrev unitMeasure := (volume : Measure ℝ).restrict (Set.Ioc 0 1)

theorem unit_mass : unitMeasure.real Set.univ = 1 := by
  rw [unitMeasure, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

def factor (x : ℝ) := (1/3-3*x^2/5)/(1-x^2/3)

-- claim: G1-t2-8@1
/-- Theorem 2.8. Translate the pixel to the origin and write a,b for
the first and second derivatives. The paired uniform interval uses
offsets ±ρz with 0 < z ≤ 1. The difference between the actual residual
and the stated rational expression is o(ρ²) when ρ tends to zero with
ρ/h tending to zero. The result needs only a second-order expansion. -/
theorem interval_noise (u : ℝ → ℝ) (hu : Measurable u) (a b : ℝ)
    (jet : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| < δ →
      |u x - u 0 - x*a - x^2*(b/2)| ≤ ε * x^2)
    (hr : ∀ n, 0 < r n) (hh : ∀ n, 0 < h n)
    (r0 : Tendsto r atTop (𝓝 0)) (ratio : Tendsto (fun n => r n / h n) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (residual unitMeasure (fun t z => u (t*z)) (u 0) (r n) (h n)
        - (-(r n)^2/2)*factor (r n*|a|/h n)*b) / (r n)^2) atTop (𝓝 0) := by
  let l := fun z => z*a
  let q := fun z : ℝ => z^2*(b/2)
  have unit : ∀ᵐ z ∂unitMeasure, |z| ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [abs_of_pos hz.1]; exact hz.2
  have J : Jet unitMeasure (fun t z => u (t*z)) (u 0) l q := by
    refine ⟨by intro t; fun_prop,⟨|a|+|b/2|+1,by positivity,?_⟩,?_⟩
    · filter_upwards [unit] with z hz
      unfold l q
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z)]
      have h2 : z^2 ≤ 1 := by nlinarith [sq_abs z,abs_nonneg z]
      constructor
      · exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans
          (by linarith [abs_nonneg (b/2)])
      exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (by linarith [abs_nonneg a])
    intro ε he
    obtain ⟨δ,hd,H⟩ := jet ε he
    refine ⟨δ,hd,fun t ht => ?_⟩
    filter_upwards [unit] with z hz
    have size : |t*z| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hz
    have e := (H _ (size.trans_lt ht)).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr size) he.le)
    simpa only [l,q,mul_pow,mul_assoc] using e
  have qi : Integrable q unitMeasure :=
    (show Continuous q by unfold q; fun_prop).integrableOn_Ioc
  have qm : (∫ z, q z ∂unitMeasure) = b/6 := by
    unfold q unitMeasure
    rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
    ring
  have H := J.residual_limit (by rw [unit_mass]; norm_num) qi hr hh r0 ratio
  rw [qm,unit_mass,div_one] at H
  have ts : Tendsto (fun n => r n*|a|/h n) atTop (𝓝 0) := by
    simpa only [div_mul_eq_mul_div,zero_mul] using ratio.mul_const |a|
  have fc : ContinuousAt factor 0 := by
    unfold factor
    fun_prop (disch := norm_num)
  have A := H.sub ((fc.tendsto.comp ts).const_mul (-1/2) |>.mul_const b)
  rw [show -(b/6) - -1/2*factor 0*b = 0 by unfold factor; ring] at A
  refine A.congr (fun n => ?_)
  have hn := hr n
  simp only [Function.comp_apply]
  field_simp

#print axioms interval_noise

abbrev angle := (volume : Measure ℝ).restrict (Set.Ioc 0 π)
abbrev halfDisk := unitMeasure.prod angle

def dx (z : ℝ × ℝ) := √z.1 * cos z.2
def dy (z : ℝ × ℝ) := √z.1 * sin z.2

def angular (a b c θ : ℝ) :=
  (a/2)*(cos θ)^2 + b*(sin θ * cos θ) + (c/2)*(sin θ)^2

theorem disk_mass : halfDisk.real Set.univ = π := by
  have angle_mass : angle.real Set.univ = π := by
    rw [angle,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [pi_pos.le]
  simpa only [Set.univ_prod_univ,unit_mass,angle_mass,one_mul] using
    (measureReal_prod_prod (μ := unitMeasure) (ν := angle) Set.univ Set.univ)

theorem angular_int (a b c : ℝ) : Integrable (angular a b c) angle :=
  (show Continuous (angular a b c) by unfold angular; fun_prop).integrableOn_Ioc

theorem disk_mean (a b c : ℝ) :
    (∫ z, z.1 * angular a b c z.2 ∂halfDisk) / halfDisk.real Set.univ = (a+c)/8 := by
  have ic : Integrable (fun θ => (cos θ)^2) angle :=
    (show Continuous (fun θ => (cos θ)^2) by fun_prop).integrableOn_Ioc
  have is : Integrable (fun θ => (sin θ)^2) angle :=
    (show Continuous (fun θ => (sin θ)^2) by fun_prop).integrableOn_Ioc
  have im : Integrable (fun θ => sin θ * cos θ) angle :=
    (show Continuous (fun θ => sin θ * cos θ) by fun_prop).integrableOn_Ioc
  rw [disk_mass, integral_prod_mul (fun s : ℝ => s) (angular a b c)]
  unfold angular
  have hci : Integrable (fun θ => (a/2)*(cos θ)^2 + b*(sin θ*cos θ)) angle :=
    (ic.const_mul _).add (im.const_mul _)
  rw [integral_add hci (is.const_mul _),
    integral_add (ic.const_mul _) (im.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  unfold unitMeasure angle
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_id,
    ← intervalIntegral.integral_of_le pi_pos.le,integral_cos_sq,
    ← intervalIntegral.integral_of_le pi_pos.le,integral_sin_mul_cos₁,
    ← intervalIntegral.integral_of_le pi_pos.le,integral_sin_sq,
    sin_zero,sin_pi,cos_zero,cos_pi]
  field_simp
  ring

theorem radius : ∀ᵐ z ∂halfDisk, dx z ^ 2 + dy z ^ 2 ≤ 1 := by
  have hs : ∀ᵐ s ∂unitMeasure, s ∈ Set.Ioc 0 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := angle)).ae hs]
    with z hz
  unfold dx dy
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,Real.sq_sqrt hz.1.le, mul_one]
  exact hz.2

def normal (t : ℝ) := (1 - 3*t^2/2)/(1-t^2/4)
def tangent (t : ℝ) := (1 - t^2/2)/(1-t^2/4)

-- claim: G1-t2-9@1
/-- Theorem 2.9. Work in orthogonal normal and tangent coordinates.
The uniform disk uses squared radius s, angle θ in (0,π] and paired
opposites. For a second-order image, subtracting the stated rational
expression from the actual method noise gives o(ρ²) as ρ/h tends to
zero. At a critical point the leading term uses the Hessian trace. -/
theorem disk_noise (u : ℝ × ℝ → ℝ) (hu : Measurable u) (p a b c : ℝ)
    (jet : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, x^2 + y^2 < δ →
      |u (x,y) - u (0,0) - p*x - ((a/2)*x^2 + b*(x*y) + (c/2)*y^2)|
        ≤ ε * (x^2+y^2))
    (hr : ∀ n, 0 < r n) (hh : ∀ n, 0 < h n)
    (r0 : Tendsto r atTop (𝓝 0)) (ratio : Tendsto (fun n => r n / h n) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (residual halfDisk (fun t z => u (t*dx z,t*dy z)) (u (0,0)) (r n) (h n)
        - (-(r n)^2/8)*(normal (r n*|p|/h n)*a + tangent (r n*|p|/h n)*c)) / (r n)^2)
      atTop (𝓝 0) := by
  let l := fun z => p*dx z
  let q := fun z : ℝ × ℝ => z.1 * angular a b c z.2
  have hs : ∀ᵐ z ∂halfDisk, z.1 ∈ Set.Ioc 0 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := angle)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hq : ∀ᵐ z ∂halfDisk,
      (a/2)*dx z^2 + b*(dx z*dy z) + (c/2)*dy z^2 = q z := by
    filter_upwards [hs] with z hz
    unfold q angular dx dy
    conv_rhs => lhs; rw [← Real.sq_sqrt hz.1.le]
    ring
  have J : Jet halfDisk (fun t z => u (t*dx z,t*dy z)) (u (0,0)) l q := by
    refine ⟨by intro t; unfold dx dy; fun_prop,?_,?_⟩
    · refine ⟨|p|+|a/2|+|b|+|c/2|+1,by positivity,?_⟩
      filter_upwards [radius,hq] with z hz hQ
      have x : |dx z| ≤ 1 := by nlinarith [sq_abs (dx z),sq_nonneg (dy z)]
      have y : |dy z| ≤ 1 := by nlinarith [sq_abs (dy z),sq_nonneg (dx z)]
      unfold l
      constructor
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) x).trans
          (by linarith [abs_nonneg (a/2),abs_nonneg b,abs_nonneg (c/2)])
      rw [← hQ]
      apply (abs_add_le _ _).trans
      apply (add_le_add_left (abs_add_le _ _) _).trans
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow]
      have h₁ : |dx z|^2 ≤ 1 := by nlinarith [abs_nonneg (dx z)]
      have h₂ : |dy z|^2 ≤ 1 := by nlinarith [abs_nonneg (dy z)]
      have hm : |dx z| * |dy z| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) y).trans x
      linarith only [mul_le_of_le_one_right (abs_nonneg (a/2)) h₁,
        mul_le_of_le_one_right (abs_nonneg b) hm, mul_le_of_le_one_right (abs_nonneg (c/2)) h₂,
        abs_nonneg p]
    intro ε he
    obtain ⟨δ,hd,H⟩ := jet ε he
    refine ⟨√δ,by positivity,fun t ht => ?_⟩
    filter_upwards [radius,hq] with z hz hQ
    have size : (t*dx z)^2 + (t*dy z)^2 ≤ t^2 := by
      rw [mul_pow,mul_pow,← mul_add]
      exact mul_le_of_le_one_right (sq_nonneg _) hz
    have e := (H _ _ (size.trans_lt (by
      rw [← sq_abs]; exact (Real.lt_sqrt (abs_nonneg _)).mp ht))).trans
        (mul_le_mul_of_nonneg_left size he.le)
    rw [← hQ]
    unfold l
    convert e using 3 <;> ring
  have qi : Integrable q halfDisk :=
    (show Integrable (fun s : ℝ => s) unitMeasure from
      continuous_id'.integrableOn_Ioc).mul_prod (angular_int a b c)
  have H := J.residual_limit (by rw [disk_mass]; exact pi_pos) qi hr hh r0 ratio
  unfold q at H
  rw [disk_mean] at H
  have ts : Tendsto (fun n => r n*|p|/h n) atTop (𝓝 0) := by
    simpa only [div_mul_eq_mul_div,zero_mul] using ratio.mul_const |p|
  have ng : ContinuousAt normal 0 := by unfold normal; fun_prop (disch := norm_num)
  have tg : ContinuousAt tangent 0 := by unfold tangent; fun_prop (disch := norm_num)
  have A := H.sub ((((ng.tendsto.comp ts).mul_const a).add
    ((tg.tendsto.comp ts).mul_const c)).const_mul (-1/8))
  rw [show -((a+c)/8) - -1/8*(normal 0*a+tangent 0*c) = 0 by unfold normal tangent; ring] at A
  refine A.congr (fun n => ?_)
  have hn := hr n
  simp only [Function.comp_apply]
  field_simp

#print axioms disk_noise

end NonLocalLib.Application.G1Neighborhood

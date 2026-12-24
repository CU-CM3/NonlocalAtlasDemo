module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E7 · Persistence at a Lebesgue point with controlled outward drift

Conditional variant of Caffarelli and Vázquez, Theorem 6.1,
arXiv:1001.0410v2 pp. 26–27. Translate the point of interest to zero.
Use the actual velocity field b, without identifying its nonlocal
pressure with the pressure of a touching function. The additional
outward drift bound and the radial form of the weak equation are
inputs. The conclusion concerns an explicitly chosen representative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Drift
open Real MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ} {b : ℝ → E → E}
  {L : ℝ → ℝ} {r R T c : ℝ}

/-- A smooth decreasing cutoff in the squared radius. -/
def cut (y : ℝ) := 1 - smoothTransition y

theorem cut_nonneg (y : ℝ) : 0 ≤ cut y := sub_nonneg.mpr (smoothTransition.le_one y)

theorem cut_le (y : ℝ) : cut y ≤ 1 := sub_le_self _ (smoothTransition.nonneg y)

theorem cut_zero {y : ℝ} (hy : 1 ≤ y) : cut y = 0 := by
  rw [cut, smoothTransition.one_of_one_le hy, sub_self]

theorem cut_deriv (y : ℝ) : HasDerivAt cut (-deriv smoothTransition y) y := by
  exact (((@smoothTransition.contDiff 1).differentiable (by simp) y).hasDerivAt.const_sub 1)

/-- The endpoint test as a function of physical position. -/
def bump (r : ℝ) (x : E) := cut (‖x‖ ^ 2 / r ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bump_zero (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) : bump r x = 0 := by
  apply cut_zero
  rw [one_le_div (sq_pos_of_pos hr)]
  exact pow_le_pow_left₀ hr.le hx 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bump_cont (r : ℝ) : Continuous (bump r : E → ℝ) :=
  continuous_const.sub (smoothTransition.continuous.comp
    ((continuous_norm.pow 2).div_const _))

theorem bump_int (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    Integrable (bump r) μ := by
  apply (bump_cont r).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h => hx (bump_zero hr h.le))

theorem mass_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < ∫ x, bump 1 x ∂μ := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E)) (bump_cont 1)
    (bump_int μ zero_lt_one) (fun x => cut_nonneg _) ?_
  simp [bump,cut,smoothTransition.zero]

theorem bump_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    (∫ x, bump r x ∂μ) = r ^ Module.finrank ℝ E * ∫ x, bump 1 x ∂μ := by
  rw [← smul_eq_mul, ← Measure.integral_comp_inv_smul_of_nonneg μ (bump 1) hr.le]
  congr 1
  funext x
  rw [bump,bump,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  congr 1
  field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem product_int {f : E → ℝ} (hf : Integrable f μ) (r : ℝ) :
    Integrable (fun x => f x * bump r x) μ := by
  apply hf.mul_bdd (c := 1) (bump_cont r).aestronglyMeasurable
  filter_upwards with x
  rw [bump, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _)]
  exact cut_le _

/-- Path variable for the radial test. -/
def path (H : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, H s

/-- Transport term of one radial test against the solution. -/
def action (u : ℝ → E → ℝ) (b : ℝ → E → E) (H : ℝ → ℝ) (P D : ℝ → ℝ → ℝ)
    (s : ℝ) (x : E) :=
  u s x * (P (path H s) (‖x‖ ^ 2) * H s + D (path H s) (‖x‖ ^ 2) * (2 * ⟪x, b s x⟫))

/-- The weak continuity equation against tests Q(A(t), ‖x‖²),
where A(t) is any primitive of an integrable function H with A(0)=0.
Assume admissibility of these absolutely continuous time tests.
Spatial support must be compact in a fixed ball of radius less than R. -/
def RadialWeak (μ : Measure E) (u : ℝ → E → ℝ) (b : ℝ → E → E) (T R : ℝ) : Prop :=
  ∀ (H : ℝ → ℝ) (Q P D : ℝ → ℝ → ℝ),
    IntervalIntegrable H volume 0 T →
    Continuous (Function.uncurry P) → Continuous (Function.uncurry D) →
    (∀ a y, HasDerivAt (fun w => Q w y) (P a y) a) →
    (∀ a y, HasDerivAt (Q a) (D a y) y) →
    (∃ r ∈ Ioo 0 R, ∀ s ∈ Icc 0 T, ∀ y ≥ r ^ 2, Q (path H s) y = 0) →
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (action u b H P D s) μ) ∧
    IntervalIntegrable (fun s => ∫ x, action u b H P D s x ∂μ) volume 0 T ∧
    (∫ x, u T x * Q (path H T) (‖x‖ ^ 2) ∂μ) -
      (∫ x, u 0 x * Q (path H 0) (‖x‖ ^ 2) ∂μ) =
      ∫ s in (0 : ℝ)..T, ∫ x, u s x *
        (P (path H s) (‖x‖ ^ 2) * H s + D (path H s) (‖x‖ ^ 2) * (2 * ⟪x, b s x⟫)) ∂μ

/-- Reciprocal squared radius expressed through the path variable. -/
def weight (r A a : ℝ) := exp (2 * (A - a)) / r ^ 2

def test (r A a y : ℝ) := cut (weight r A a * y)
def first (r A a y : ℝ) := -deriv smoothTransition (weight r A a * y) * (-2 * weight r A a * y)
def second (r A a y : ℝ) := -deriv smoothTransition (weight r A a * y) * weight r A a

theorem weight_cont (r A : ℝ) : Continuous (weight r A) :=
  (continuous_const.mul (continuous_const.sub continuous_id')).rexp.div_const _

theorem deriv_cont : Continuous (deriv smoothTransition) :=
  (@smoothTransition.contDiff 1).continuous_deriv le_rfl

theorem test_first (r A a y : ℝ) : HasDerivAt (fun w => test r A w y) (first r A a y) a := by
  have hw : HasDerivAt (weight r A) (-2 * weight r A a) a := by
    convert ((((hasDerivAt_id' a).const_sub A).const_mul 2).exp.div_const (r ^ 2)) using 1
    · rfl
    · unfold weight
      ring
  exact (cut_deriv _).comp a (hw.mul_const y)

theorem test_second (r A a y : ℝ) : HasDerivAt (test r A a) (second r A a y) y := by
  have h := (hasDerivAt_id' y).const_mul (weight r A a)
  rw [mul_one] at h
  exact (cut_deriv _).comp y h

theorem path_le (hi : IntervalIntegrable L volume 0 T) (hL : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] L)
    {s : ℝ} (hs : s ∈ Icc 0 T) : path L s ≤ path L T := by
  apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 _ hi
  exact hL

theorem weight_ge {A a y : ℝ} (hr : 0 < r) (ha : a ≤ A) (hy : r ^ 2 ≤ y) :
    1 ≤ weight r A a * y := by
  have hw := one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ha))
  unfold weight
  rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hr)]
  exact hy.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hy) hw)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_sign (hr : 0 < r) (hrR : r < R) (hi : IntervalIntegrable L volume 0 T)
    (hL : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] L) {s : ℝ} (hs : s ∈ Icc 0 T) (x : E)
    (drift : ‖x‖ < R → ⟪x, b s x⟫ ≤ L s * ‖x‖ ^ 2) :
    0 ≤ first r (path L T) (path L s) (‖x‖ ^ 2) * L s +
      second r (path L T) (path L s) (‖x‖ ^ 2) * (2 * ⟪x, b s x⟫) := by
  let w := weight r (path L T) (path L s)
  have hw : 0 < w := div_pos (exp_pos _) (sq_pos_of_pos hr)
  unfold first second
  by_cases hx : ‖x‖ < R
  · have d : 0 ≤ deriv smoothTransition (w * ‖x‖ ^ 2) := smoothTransition.monotone.deriv_nonneg
    have h := mul_nonneg (mul_nonneg d hw.le) (sub_nonneg.mpr (drift hx))
    dsimp [w] at h
    linarith only [h]
  · have hx' := hrR.trans_le (le_of_not_gt hx)
    have h : 1 < w * ‖x‖ ^ 2 :=
      (weight_ge hr (path_le hi hL hs) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx' hr.le (by norm_num : 2 ≠ 0)) hw)
    have he : smoothTransition =ᶠ[𝓝 (w * ‖x‖ ^ 2)] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds h] with y hy
      exact smoothTransition.one_of_one_le hy.le
    dsimp [w] at he
    simp [he.deriv_eq]

def innerRadius (r A : ℝ) := r * exp (-A)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem at_start (hr : 0 < r) (x : E) (L : ℝ → ℝ) (T : ℝ) :
    test r (path L T) (path L 0) (‖x‖ ^ 2) = bump (innerRadius r (path L T)) x := by
  have h0 : path L 0 = 0 := intervalIntegral.integral_same
  rw [test,bump,weight,h0,sub_zero,innerRadius,Real.exp_neg,two_mul,Real.exp_add]
  congr 1
  field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem at_end (r : ℝ) (x : E) (L : ℝ → ℝ) (T : ℝ) :
    test r (path L T) (path L T) (‖x‖ ^ 2) = bump r x := by
  rw [test,bump,weight,sub_self,mul_zero,Real.exp_zero]
  congr 1
  ring

/-- An almost everywhere formulation, with no sign condition on the
drift outside the initial ball. -/
def Outward (μ : Measure E) (u : ℝ → E → ℝ) (b : ℝ → E → E) (L : ℝ → ℝ) (R T : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂μ, 0 ≤ u s x ∧
    (‖x‖ < R → ⟪x, b s x⟫ ≤ L s * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem transfer (ht : 0 < T) (hr : 0 < r) (hrR : r < R)
    (hi : IntervalIntegrable L volume 0 T) (hL : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] L)
    (hd : Outward μ u b L R T) (hw : RadialWeak μ u b T R) :
    (∫ x, u 0 x * bump (innerRadius r (path L T)) x ∂μ) ≤ ∫ x, u T x * bump r x ∂μ := by
  have hwc : Continuous (fun z : ℝ × ℝ => weight r (path L T) z.1) :=
    (weight_cont _ _).comp continuous_fst
  have hd' := (deriv_cont.comp (hwc.mul continuous_snd)).neg
  have hc : Continuous (Function.uncurry (first r (path L T))) :=
    hd'.mul ((continuous_const.mul hwc).mul continuous_snd)
  have hc' : Continuous (Function.uncurry (second r (path L T))) := hd'.mul hwc
  have support : ∃ q ∈ Ioo 0 R, ∀ s ∈ Icc 0 T, ∀ y ≥ q ^ 2, test r (path L T) (path L s) y = 0 :=
    ⟨r, ⟨hr,hrR⟩, fun _ hs _ hy => cut_zero (weight_ge hr (path_le hi hL hs) hy)⟩
  have eq := (hw L _ _ _ hi hc hc' (test_first _ _) (test_second _ _) support).2.2
  simp only [at_start hr,at_end,intervalIntegral.integral_of_le ht.le] at eq
  rw [← sub_nonneg,eq]
  apply integral_nonneg_of_ae
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with s hs hs'
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  exact mul_nonneg hx.1 (radial_sign hr hrR hi hL ⟨hs'.1.le, hs'.2⟩ x hx.2)

theorem terminal_bound {f : E → ℝ} (hf : Integrable f μ) (hr : 0 < r) :
    (∫ x, f x * bump r x ∂μ) ≤ f 0 * (∫ x, bump r x ∂μ) +
      ∫ x in ball 0 r, |f x - f 0| ∂μ := by
  have h0 : IntegrableOn (fun _ : E => f 0) (ball 0 r) μ :=
    integrableOn_const measure_ball_lt_top.ne
  have hd : Integrable ((ball (0 : E) r).indicator (fun x => |f x - f 0|)) μ :=
    IntegrableOn.integrable_indicator ((hf.integrableOn.sub h0).abs) measurableSet_ball
  rw [← integral_const_mul, ← integral_indicator measurableSet_ball,
    ← integral_add ((bump_int μ hr).const_mul (f 0)) hd]
  apply integral_mono (product_int hf _) (((bump_int μ hr).const_mul _).add hd)
  intro x
  dsimp
  by_cases hx : x ∈ ball (0 : E) r
  · rw [indicator_of_mem hx]
    have hl : 0 ≤ bump r x := cut_nonneg _
    have hu : bump r x ≤ 1 := cut_le _
    have he := (mul_le_mul_of_nonneg_right (le_abs_self (f x - f 0)) hl).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
    linarith only [he]
  · rw [indicator_of_notMem hx]
    rw [mem_ball, dist_zero_right] at hx
    simp [bump_zero hr (le_of_not_gt hx)]

theorem initial_bound {f : E → ℝ} (hf : Integrable f μ)
    (h0 : ∀ᵐ x ∂μ, ‖x‖ < R → c ≤ f x) (hr : 0 < r) (hrR : r ≤ R) :
    c * (∫ x, bump r x ∂μ) ≤ ∫ x, f x * bump r x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae ((bump_int μ hr).const_mul c) (product_int hf _)
  filter_upwards [h0] with x hx
  by_cases h : ‖x‖ < R
  · exact mul_le_mul_of_nonneg_right (hx h) (cut_nonneg _)
  · simp [bump_zero hr (hrR.trans (le_of_not_gt h))]

/-- Lebesgue point at the origin, with r^n as normalization. For a
Haar measure, the omitted volume of the unit ball is fixed. -/
def LebesguePoint (μ : Measure E) (f : E → ℝ) : Prop :=
  Tendsto (fun r : ℝ => (∫ x in ball 0 r, |f x - f 0| ∂μ) / r ^ Module.finrank ℝ E)
    (𝓝[>] 0) (𝓝 0)

theorem scale_bound (ht : 0 < T) (hr : 0 < r) (hrR : r < R)
    (hi : IntervalIntegrable L volume 0 T) (hL : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] L)
    (hd : Outward μ u b L R T) (hw : RadialWeak μ u b T R)
    (h0 : ∀ᵐ x ∂μ, ‖x‖ < R → c ≤ u 0 x)
    (hi0 : Integrable (u 0) μ) (hiT : Integrable (u T) μ) :
    (c * exp (-(Module.finrank ℝ E : ℝ) * path L T) - u T 0) * (∫ x, bump 1 x ∂μ) ≤
      (∫ x in ball 0 r, |u T x - u T 0| ∂μ) / r ^ Module.finrank ℝ E := by
  have ha : 0 ≤ path L T := by
    unfold path
    rw [intervalIntegral.integral_of_le ht.le]
    exact integral_nonneg_of_ae hL
  have he : 0 < innerRadius r (path L T) := mul_pos hr (exp_pos _)
  have hh : innerRadius r (path L T) ≤ R :=
    (mul_le_of_le_one_right hr.le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans hrR.le
  have H := (initial_bound hi0 h0 he hh).trans
    ((transfer ht hr hrR hi hL hd hw).trans (terminal_bound hiT hr))
  rw [bump_mass μ he,bump_mass μ hr,innerRadius,mul_pow] at H
  rw [neg_mul, ← mul_neg, exp_natCast_mul, le_div_iff₀ (pow_pos hr _)]
  linarith only [H]

-- claim: E7-t6-1@2
/-- Quantitative persistence at a spatial Lebesgue point. This uses
a weak continuity equation admitting radial tests with absolutely
continuous time paths. The drift hypothesis is extra. No claim is
made for arbitrary pointwise representatives or uncontrolled drift. -/
theorem persistence (ht : 0 < T) (hr : 0 < R) (hc : 0 < c)
    (hi : IntervalIntegrable L volume 0 T) (hL : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] L)
    (hd : Outward μ u b L R T) (hw : RadialWeak μ u b T R)
    (h0 : ∀ᵐ x ∂μ, ‖x‖ < R → c ≤ u 0 x)
    (hi0 : Integrable (u 0) μ) (hiT : Integrable (u T) μ) (hp : LebesguePoint μ (u T)) :
    c * exp (-(Module.finrank ℝ E : ℝ) * (∫ s in (0 : ℝ)..T, L s)) ≤ u T 0 ∧ 0 < u T 0 := by
  have h : (c * exp (-(Module.finrank ℝ E : ℝ) * path L T) - u T 0) *
      (∫ x, bump 1 x ∂μ) ≤ 0 := by
    apply ge_of_tendsto hp
    filter_upwards [Ioo_mem_nhdsGT hr] with r hq
    exact scale_bound ht hq.1 hq.2 hi hL hd hw h0 hi0 hiT
  have h' := sub_nonpos.mp (nonpos_of_mul_nonpos_left h (mass_pos μ))
  exact ⟨h', (mul_pos hc (exp_pos _)).trans_le h'⟩

#print axioms persistence

end NonLocalLib.Application.E7Drift

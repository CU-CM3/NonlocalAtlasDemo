module

public import NonLocalLib.Kernel.PrincipalValue
public import NonLocalLib.Kernel.Angular
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-order Laplacian on the ball

Along every chord of the ball, the square root of the quadratic distance
to the boundary reduces to a translated and scaled semicircle. The paired
ray computation is continuous in the direction and the truncation radius
after cancellation of the logarithmic singularities.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped Real RealInnerProductSpace

namespace NonLocalLib.Kernel.HalfLaplacian

open PrincipalValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square root of the positive part of 1−‖x‖². -/
def profile (x : E) : ℝ := cap ‖x‖

omit [InnerProductSpace ℝ E] in
theorem continuous_profile : Continuous (profile : E → ℝ) :=
  continuous_cap.comp continuous_norm

/-- The half-length of the chord in direction ω through x. -/
def width (x : E) (ω : sphere (0 : E) 1) : ℝ :=
  Real.sqrt (1 - ‖x‖ ^ 2 + ⟪x, ω.val⟫ ^ 2)

/-- Coordinate of x measured from the midpoint, in units of half-length. -/
def coord (x : E) (ω : sphere (0 : E) 1) : ℝ :=
  ⟪x, ω.val⟫ / width x ω

variable {x : E} (hx : ‖x‖ < 1) (ω : sphere (0 : E) 1) {ε : ℝ}

include hx in
theorem width_pos : 0 < width x ω := by
  have inside : ‖x‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [norm_nonneg x], hx⟩
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (radicand inside) (sq_nonneg _))

include hx in
theorem width_sq : width x ω ^ 2 = 1 - ‖x‖ ^ 2 + ⟪x, ω.val⟫ ^ 2 := by
  have inside : ‖x‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [norm_nonneg x], hx⟩
  exact Real.sq_sqrt (add_nonneg (radicand inside).le (sq_nonneg _))

include hx in
theorem margin (hε : 0 ≤ ε) (small : ε < 1 - ‖x‖) :
    |coord x ω| + ε / width x ω < 1 := by
  have hp := width_pos hx ω
  have le := abs_real_inner_le_norm x ω.val
  rw [mem_sphere_zero_iff_norm.mp ω.property, mul_one] at le
  rw [coord, abs_div, abs_of_pos hp, ← add_div, div_lt_one hp]
  have rad : 0 < 1 - (‖x‖ + ε) ^ 2 := radicand
    ⟨by linarith only [norm_nonneg x, hε], by linarith only [small]⟩
  nlinarith only [hp, width_sq hx ω, rad, mul_le_mul_of_nonneg_right le hε,
    sq_abs ⟪x, ω.val⟫, abs_nonneg ⟪x, ω.val⟫, hε]

include hx in
theorem coordinate : coord x ω ∈ Ioo (-1 : ℝ) 1 := by
  have small := margin hx ω le_rfl (sub_pos.mpr hx)
  rw [zero_div, add_zero] at small
  exact abs_lt.mp small

include hx in
theorem chord (t : ℝ) :
    profile (x + t • ω.val) = width x ω * cap (coord x ω + t / width x ω) := by
  have hp := width_pos hx ω
  have rad : 1 - ‖x + t • ω.val‖ ^ 2 =
      width x ω ^ 2 * (1 - (coord x ω + t / width x ω) ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp ω.property, mul_one, sq_abs, coord, ← add_div, div_pow,
      mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'), width_sq hx]
    ring
  unfold profile cap
  rw [rad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]

/-- The paired numerator of the n-dimensional integral. -/
def pair (x : E) (ω : sphere (0 : E) 1) (t : ℝ) : ℝ :=
  ((profile x - profile (x + t • ω.val)) +
    (profile x - profile (x + -(t • ω.val)))) / t ^ 2

/-- The continuous extension of the sum of ray integrals to ε = 0. -/
def response (x : E) (ω : sphere (0 : E) 1) (ε : ℝ) : ℝ :=
  π + regular (coord x ω) (coord x ω - ε / width x ω) -
    regular (coord x ω) (coord x ω + ε / width x ω)

include hx in
theorem scaled_pair {t : ℝ} (ht : 0 < t) :
    pair x ω (width x ω * t) =
      (width x ω)⁻¹ * (ray (coord x ω) t + ray (-(coord x ω)) t) := by
  have hp := width_pos hx ω
  have center : profile x = width x ω * cap (coord x ω) := by
    simpa only [zero_smul, add_zero, zero_div] using chord hx ω 0
  rw [pair, ← neg_smul, chord hx, chord hx, center, neg_div,
    mul_div_cancel_left₀ _ hp.ne', ray, ray, cap_neg,
    show -coord x ω + t = -(coord x ω + -t) by ring, cap_neg]
  field_simp

include hx in
/-- Exact evaluation on a translated chord with the physical cutoff ε.
The chord need not have its midpoint at x. -/
theorem pair_integral (hε : 0 < ε) (small : ε < 1 - ‖x‖) :
    (∫ t in Ioi ε, pair x ω t) = response x ω ε := by
  have hp := width_pos hx ω
  have positive := div_pos hε hp
  have m := margin hx ω hε.le small
  have eq := paired_rays (coordinate hx ω) positive
    (by linarith only [m, le_abs_self (coord x ω)])
    (by linarith only [m, neg_le_abs (coord x ω)])
  calc
    _ = width x ω • ∫ t in Ioi (ε / width x ω), pair x ω (width x ω * t) := by
      rw [integral_comp_mul_left_Ioi' _ _ hp, mul_div_cancel₀ _ hp.ne']
    _ = width x ω • ∫ t in Ioi (ε / width x ω),
        (width x ω)⁻¹ * (ray (coord x ω) t + ray (-(coord x ω)) t) := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        scaled_pair hx ω (positive.trans ht)
    _ = _ := by
      rw [integral_const_mul, integral_add (ray_integrable _ positive) (ray_integrable _ positive),
        smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
      exact eq

/-- Clip a radius to a compact interval inside the distance to the boundary.
This is used only to construct a global continuous parameter integral. -/
def safeRadius (x : E) (r : ℝ) : ℝ := min (max r 0) ((1 - ‖x‖) / 2)

omit [InnerProductSpace ℝ E] in
include hx in
theorem safe (r : ℝ) :
    0 ≤ safeRadius x r ∧ safeRadius x r < 1 - ‖x‖ :=
  ⟨le_min (le_max_right _ _) (half_pos (sub_pos.mpr hx)).le,
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hx))⟩

include hx in
theorem continuous_response :
    Continuous (Function.uncurry fun r ω => response x ω (safeRadius x r)) := by
  have ci : Continuous (fun w : sphere (0 : E) 1 => ⟪x, w.val⟫) :=
    continuous_const.inner continuous_subtypeVal
  have cw : Continuous (width x) := (continuous_const.add (ci.pow 2)).sqrt
  have cc : Continuous (coord x) := ci.div cw fun w => (width_pos hx w).ne'
  have cs : Continuous (safeRadius x) := (continuous_id.max continuous_const).min continuous_const
  let p := fun z : ℝ × sphere (0 : E) 1 => coord x z.2
  let q := fun z : ℝ × sphere (0 : E) 1 => safeRadius x z.1 / width x z.2
  have cp : Continuous p := cc.comp continuous_snd
  have cq : Continuous q := (cs.comp continuous_fst).div (cw.comp continuous_snd)
    (fun z => (width_pos hx z.2).ne')
  rw [continuous_iff_continuousAt]
  intro z
  have m : |p z| + q z < 1 := margin hx z.2 (safe hx z.1).1 (safe hx z.1).2
  have hq : 0 ≤ q z := div_nonneg (safe hx z.1).1 (width_pos hx z.2).le
  have interior : p z ∈ Ioo (-1 : ℝ) 1 := coordinate hx z.2
  have hm : p z - q z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [m, neg_le_abs (p z)], by linarith only [interior.2, hq]⟩
  have hp : p z + q z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [interior.1, hq], by linarith only [m, le_abs_self (p z)]⟩
  have left := ContinuousAt.comp (f := fun s => (p s, p s - q s)) (x := z)
    (continuousAt_regular interior hm)
    (cp.prodMk (cp.sub cq)).continuousAt
  have right := ContinuousAt.comp (f := fun s => (p s, p s + q s)) (x := z)
    (continuousAt_regular interior hp)
    (cp.prodMk (cp.add cq)).continuousAt
  exact (continuousAt_const.add left).sub right

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The singular integral with its physical ball removed, before multiplying
by the dimension-dependent normalization. -/
def truncated (u : E → ℝ) (x : E) (ε : ℝ) : ℝ :=
  ∫ y in {y : E | ε < ‖x - y‖}, (u x - u y) / ‖x - y‖ ^ (finrank ℝ E + 1) ∂μ

omit [Nontrivial E] in
theorem centered (u : E → ℝ) (x : E) (ε : ℝ) :
    truncated μ u x ε = ∫ h, Angular.cut (fun z => u x - u (x + z)) ε h ∂μ := by
  have m : MeasurableSet {y : E | ε < ‖x - y‖} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  rw [truncated, ← integral_indicator m, ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  refine Eventually.of_forall fun h => ?_
  simp only [indicator, mem_ofPred_eq, sub_add_cancel_left, norm_neg, Angular.cut]

/-- At every interior point of the ball the principal value exists and
equals π/2 times the area of the unit sphere, for the chosen Haar measure. -/
theorem principalValue (inside : ‖x‖ < 1) :
    Tendsto (truncated μ profile x) (𝓝[>] 0) (𝓝 (μ.toSphere.real univ * π / 2)) := by
  let F := fun r (w : sphere (0 : E) 1) => response x w (safeRadius x r)
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have cont : Continuous (fun r => ∫ w, F r w ∂μ.toSphere) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ.toSphere) (f := F)
        (continuous_response inside) isCompact_univ)
  have atzero : (∫ w, F 0 w ∂μ.toSphere) = μ.toSphere.real univ * π := by
    have rad : safeRadius x 0 = 0 := by
      rw [safeRadius, max_self, min_eq_left (half_pos (sub_pos.mpr inside)).le]
    have f0 : F 0 = fun _ => π := by
      ext w
      simp [F, rad, response]
    rw [f0, integral_const, smul_eq_mul]
  have lim : Tendsto (fun r => ∫ w, F r w ∂μ.toSphere) (𝓝[>] 0) (𝓝 (μ.toSphere.real univ * π)) :=
    atzero ▸ cont.continuousAt.continuousWithinAt
  refine (lim.div_const 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr inside))] with r hr
  have rad : safeRadius x r = r := by
    rw [safeRadius, max_eq_left hr.1.le, min_eq_left hr.2.le]
  have small := hr.2.trans (half_lt_self (sub_pos.mpr inside))
  have meas : Measurable (fun h => profile x - profile (x + h)) :=
    measurable_const.sub (continuous_profile.measurable.comp (measurable_const.add measurable_id))
  have bound (h : E) : |profile x - profile (x + h)| ≤ 1 := by
    unfold profile
    exact abs_le.mpr ⟨by linarith only [cap_nonneg ‖x‖, cap_le_one ‖x + h‖],
      by linarith only [cap_nonneg ‖x + h‖, cap_le_one ‖x‖]⟩
  rw [centered, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm _ (2 : ℝ),
    Angular.opposite μ hr.1 meas bound]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    rw [show F r w = response x w r by unfold F; rw [rad]]
    exact (pair_integral inside w hr.1 small).symm

end NonLocalLib.Kernel.HalfLaplacian

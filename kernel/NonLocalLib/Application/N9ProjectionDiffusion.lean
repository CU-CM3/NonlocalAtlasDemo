module

public import NonLocalLib.Application.N9ProjectionSine
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N9 · The diffusion symbol in dimension three

Du and Tian, arXiv:1805.08261v2 (2019), pp. 5–6, (2.8) and (3.7).
https://arxiv.org/pdf/1805.08261v2

At fixed horizon the moment and compact support suffice. The angular
integral supplies a lower bound even if the kernel has no positive
pointwise lower bound near zero.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.FixedHorizon
open MeasureTheory Set Real Filter Topology

variable {δ β ε c A : ℝ}

/-- At the fixed horizon q(r) is r² times the scalar diffusion kernel,
extended by zero. Its second moment is strictly positive and finite. -/
structure Diffusion (q : ℝ → ℝ) (δ : ℝ) : Prop where
  horizon : 0 < δ
  nonnegative : ∀ r, 0 ≤ q r
  support : ∀ r, r ∉ Ioc 0 δ → q r = 0
  moment : 0 < (∫ r, r ^ 2 * q r)

variable {q : ℝ → ℝ}

lemma Diffusion.integrable (hq : Diffusion q δ) : Integrable (fun r => r ^ 2 * q r) := by
  by_contra h
  exact hq.moment.ne' (integral_undef h)

lemma Diffusion.measurable (hq : Diffusion q δ) : AEMeasurable q volume := by
  have he : (fun r => r^2 * q r / r^2) = q := by
    funext r
    by_cases hr : r = 0
    · subst r
      simp [hq.support 0 (by simp)]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hr)
  rw [← he]
  exact hq.integrable.aemeasurable.div (measurable_id.pow_const 2).aemeasurable

def diffusionIntegrand (t φ : ℝ) := sin φ * (1 - cos (t * cos φ))

def average (t : ℝ) := ∫ φ in angles, diffusionIntegrand t φ

lemma average_nonneg (t : ℝ) : 0 ≤ average t :=
  integral_nonneg_of_ae <| ae_restrict_of_forall_mem measurableSet_Icc
    (fun _ hφ => mul_nonneg (angle_nonneg hφ).2 (sub_nonneg.mpr (cos_le_one _)))

lemma average_small {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 2) :
    (π/6) * (1/2 * (2/π^2 * (1/2)^2)) * t^2 ≤ average t := by
  have hi : IntegrableOn (diffusionIntegrand t) angles volume :=
    (show Continuous (diffusionIntegrand t) by unfold diffusionIntegrand; fun_prop).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hn (φ : ℝ) (hφ : φ ∈ angles) : 0 ≤ diffusionIntegrand t φ :=
    mul_nonneg (angle_nonneg hφ).2 (sub_nonneg.mpr (cos_le_one _))
  have hb (φ : ℝ) (hφ : φ ∈ sector) :
      1/2 * (2/π^2 * (t * (1/2)) ^ 2) ≤ diffusionIntegrand t φ := by
    obtain ⟨hc, hsin⟩ := sector_lower hφ
    have he : |t * cos φ| ≤ π := by
      rw [abs_of_nonneg (mul_nonneg ht (by linarith))]
      exact (mul_le_of_le_one_right ht (cos_le_one _)).trans (hs.trans (by linarith [pi_gt_three]))
    have hq : (t * (1/2)) ^ 2 ≤ (t * cos φ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hc ht) _
    have hu : 2 / π ^ 2 * (t * (1/2)) ^ 2 ≤ 1 - cos (t * cos φ) :=
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 / π ^ 2)).trans
        (by linarith [cos_le_one_sub_mul_cos_sq he])
    exact mul_le_mul hsin hu (by positivity) (by linarith)
  exact le_trans (le_of_eq (by ring)) (sector_integral hi hn hb)

lemma average_large {t : ℝ} (ht : 2 ≤ t) : 1/2 ≤ average t := by
  have hp : 0 < t := by linarith
  have hs (x : ℝ) :
      HasDerivAt (fun u => -cos u + sin (t * cos u) / t) (diffusionIntegrand t x) x := by
    convert (hasDerivAt_cos x).neg.add
      (((hasDerivAt_cos x).const_mul t).sin.div_const t) using 1
    unfold diffusionIntegrand
    field_simp
    ring
  have hi : IntervalIntegrable (diffusionIntegrand t) volume 0 (π/2) :=
    (show Continuous (diffusionIntegrand t) by unfold diffusionIntegrand; fun_prop).intervalIntegrable _ _
  rw [average, angles, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by positivity : 0 ≤ π/2), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hs x) hi]
  simp only [cos_pi_div_two, neg_zero, mul_zero, sin_zero, zero_div, add_zero, cos_zero, mul_one]
  have he : sin t / t ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [sin_le_one t])
  linarith

/-- The angular lower bound can be expressed against exactly the radial
moment weight. The constant is allowed to depend on the fixed horizon. -/
lemma average_lower (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 1 ≤ A → ∀ r ∈ Ioc 0 δ, K * r^2 ≤ average (A*r) := by
  let b := (π/6) * (1/2 * (2/π^2 * (1/2)^2))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min b (1/2 / δ^2), by positivity, ?_⟩
  intro A hA r hr
  have hrp := hr.1
  have hle : r ≤ A*r := le_mul_of_one_le_left hrp.le hA
  rcases le_total (A*r) 2 with hs | hs
  · exact (mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ hrp.le hle 2)
      (sq_nonneg _) hb.le).trans (average_small (hrp.le.trans hle) hs)
  · refine le_trans ?_ (average_large hs)
    calc
      _ ≤ 1/2 / δ^2 * δ^2 := mul_le_mul (min_le_right _ _)
        (pow_le_pow_left₀ hrp.le hr.2 2) (sq_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)

def integrand (q : ℝ → ℝ) (A φ r : ℝ) := q r * diffusionIntegrand (A*r) φ

/-- Formula (3.7) in dimension three. The area factor r² is in q. -/
def diffusionSymbol (q : ℝ → ℝ) (A : ℝ) :=
  4 * π * ∫ φ in angles, ∫ r, integrand q A φ r

lemma integrand_bound (hq : Diffusion q δ) (A φ r : ℝ) :
    ‖integrand q A φ r‖ ≤ (A ^ 2 / 2) * (r ^ 2 * q r) := by
  let t := A*r*cos φ
  have hc : 1 - cos t ≤ t ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := t)]
  have hsq : t^2 ≤ (A*r)^2 := by
    unfold t
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [one_pow] using sq_le_sq.mpr (by simpa using abs_cos_le_one φ : |cos φ| ≤ |(1 : ℝ)|))
  rw [integrand, diffusionIntegrand, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (hq.nonnegative r), abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  calc
    _ ≤ q r * (1 * ((A*r)^2/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (abs_sin_le_one _) (hc.trans (by linarith)) (sub_nonneg.mpr (cos_le_one t))
        zero_le_one) (hq.nonnegative r)
    _ = _ := by ring

lemma integrand_integrable (hq : Diffusion q δ) (A : ℝ) :
    Integrable (Function.uncurry (integrand q A))
      ((volume.restrict angles).prod volume) := by
  have hc : Integrable (fun _ : ℝ => A ^ 2 / 2) (volume.restrict angles) :=
    integrableOn_const (show volume angles ≠ ⊤ by unfold angles; finiteness)
  have hm : Continuous (fun z : ℝ × ℝ => diffusionIntegrand (A*z.2) z.1) := by
    unfold diffusionIntegrand
    fun_prop
  refine (hc.mul_prod hq.integrable).mono' ?_
    (Filter.Eventually.of_forall fun z => integrand_bound hq A z.1 z.2)
  exact (hq.measurable.comp_snd.mul hm.measurable.aemeasurable).aestronglyMeasurable

lemma diffusion_swap (hq : Diffusion q δ) (A : ℝ) :
    diffusionSymbol q A = 4 * π * ∫ r, q r * average (A*r) := by
  rw [diffusionSymbol, integral_integral_swap (integrand_integrable hq A)]
  simp only [integrand, average, integral_const_mul]

theorem diffusion_lower (hq : Diffusion q δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ A : ℝ, 1 ≤ A → L ≤ diffusionSymbol q A := by
  obtain ⟨K,hK,h⟩ := average_lower hq.horizon
  have hp := hq.moment
  refine ⟨4 * π * (K * (∫ r, r ^ 2 * q r)), by positivity, ?_⟩
  intro A hA
  have hi : Integrable (fun r => q r * average (A*r)) := by
    simpa only [Function.uncurry, integrand, average, integral_const_mul] using
      (integrand_integrable hq A).integral_prod_right
  rw [diffusion_swap hq, ← integral_const_mul K]
  refine mul_le_mul_of_nonneg_left (integral_mono (hq.integrable.const_mul K) hi ?_) (by positivity)
  intro r
  dsimp
  by_cases hr : r ∈ Ioc 0 δ
  · rw [← mul_assoc, mul_comm (q r)]
    exact mul_le_mul_of_nonneg_right (h A hA r hr) (hq.nonnegative r)
  · simp [hq.support _ hr]

#print axioms average_lower
#print axioms diffusion_lower

end NonLocalLib.Application.N9.FixedHorizon

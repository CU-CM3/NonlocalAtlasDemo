module

public import NonLocalLib.Application.N9Projection
public import NonLocalLib.Application.N9Series
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Unit radial kernels in dimension two or three

Du and Tian, arXiv:1805.08261v2 (2019), pp. 5–8, 10, 13.
https://arxiv.org/pdf/1805.08261v2

We use (3.7)–(3.9) in their unit-radius forms from the estimates on
pp. 10 and 13. The scalar pressure symbol is the longitudinal one.
The dimensional constants are computed with the exact angular integrals.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {δ β ν η t a b : ℝ} {q g ω w : ℝ → ℝ}

def area (d : ℕ) : ℝ := if d = 2 then 2 * π else 4 * π

def angular (d : ℕ) : ℝ := if d = 2 then 4 else 4 * π

def weight (d : ℕ) (φ : ℝ) : ℝ := if d = 2 then 1 else sin φ

lemma area_pos (d : ℕ) : 0 < area d := by unfold area; split <;> positivity

lemma angular_pos (d : ℕ) : 0 < angular d := by unfold angular; split <;> positivity

lemma weight_continuous (d : ℕ) : Continuous (weight d) := by
  unfold weight
  by_cases h : d = 2
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact continuous_sin

lemma weight_min (d : ℕ) (φ : ℝ) : sin φ ≤ weight d φ := by
  unfold weight
  split
  · exact sin_le_one _
  · exact le_rfl

def angularMoment (d : ℕ) := ∫ φ in angles, weight d φ * (cos φ) ^ 2

lemma angular_two : angularMoment 2 = π/4 := by
  let F (φ : ℝ) := φ/2 + sin (2*φ)/4
  have hd (φ : ℝ) : HasDerivAt F (weight 2 φ * cos φ ^ 2) φ := by
    unfold F
    convert ((hasDerivAt_id' φ).div_const 2).add
      ((((hasDerivAt_id' φ).const_mul 2).sin).div_const 4) using 1
    simp only [weight, ite_true, one_mul, cos_two_mul]
    ring
  have hi : IntervalIntegrable (fun φ => weight 2 φ * cos φ ^ 2) volume 0 (π/2) :=
    ((weight_continuous 2).mul (continuous_cos.pow 2)).intervalIntegrable _ _
  rw [angularMoment, angles, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by positivity : 0 ≤ π/2), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) hi]
  unfold F
  rw [show 2 * (π/2) = π by ring, sin_pi, mul_zero, sin_zero]
  ring

lemma angular_three : angularMoment 3 = 1/3 := by
  let F (φ : ℝ) := -(cos φ ^ 3)/3
  have hd (φ : ℝ) : HasDerivAt F (weight 3 φ * cos φ ^ 2) φ := by
    unfold F
    convert (((hasDerivAt_cos φ).pow 3).neg.div_const 3) using 1
    norm_num [weight]
    ring
  have hi : IntervalIntegrable (fun φ => weight 3 φ * cos φ ^ 2) volume 0 (π/2) :=
    ((weight_continuous 3).mul (continuous_cos.pow 2)).intervalIntegrable _ _
  rw [angularMoment, angles, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by positivity : 0 ≤ π/2), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) hi]
  norm_num [F]

lemma angular_area (hd : d = 2 ∨ d = 3) :
    angular d * angularMoment d * (d : ℝ) = area d := by
  rcases hd with rfl | rfl
  · rw [angular_two]; norm_num [angular, area]; ring
  · rw [angular_three]; norm_num [angular, area]; ring

/-- Radial Jacobian included, extended by zero outside the unit interval. -/
def radial (d : ℕ) (ω : ℝ → ℝ) (r : ℝ) :=
  if r ∈ Ioo 0 1 then r ^ (d - 1) * ω r else 0

/-- Assumptions 1 and 5 in polar coordinates, before rescaling.
The displayed unit-radius symbols below carry the horizon powers. -/
structure Data (d : ℕ) (ω w : ℝ → ℝ) (β : ℝ) : Prop where
  dimension : d = 2 ∨ d = 3
  diffusion_nonneg : ∀ r ∈ Ioo 0 1, 0 ≤ ω r
  gradient_nonneg : ∀ r ∈ Ioo 0 1, 0 ≤ w r
  diffusion_mass : area d * (∫ r, r^2 * radial d ω r) = 2 * (d : ℝ)
  gradient_mass : area d * (∫ r, r * radial d w r) = (d : ℝ)
  exponent : β ∈ Ioo (-1) 1
  monotone : AntitoneOn (fun r => r ^ (d - 1) * w r) (Ioo 0 1)
  fractional : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
    ∀ r ∈ Ioo 0 ε, w r = c / r ^ ((d : ℝ) + β)

lemma radial_nonnegative (h : ∀ r ∈ Ioo 0 1, 0 ≤ ω r) (d : ℕ) (r : ℝ) :
    0 ≤ radial d ω r := by
  unfold radial
  split
  · rename_i hr
    exact mul_nonneg (pow_nonneg hr.1.le _) (h r hr)
  · exact le_rfl

lemma Data.pos (H : Data d ω w β) : 0 < (d : ℝ) := by
  rcases H.dimension with rfl | rfl <;> norm_num

lemma Data.diffusion (H : Data d ω w β) : Diffusion (radial d ω) 1 := by
  refine ⟨one_pos, radial_nonnegative H.diffusion_nonneg d, ?_, ?_⟩
  · intro r hr
    exact ite_eq_right fun h => hr ⟨h.1,h.2.le⟩
  · by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (area_pos d).le h
    linarith [H.diffusion_mass, H.pos]

lemma Data.gradient (H : Data d ω w β) : Gradient (radial d w) β := by
  refine ⟨H.exponent.1, radial_nonnegative H.gradient_nonneg d, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ite_eq_right fun h => hr.not_gt h.1
  · intro x hx y hy hxy
    by_cases h : y < 1
    · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx,hxy.trans_lt h⟩
      have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy,h⟩
      rw [radial, radial, ite_eq_left hx', ite_eq_left hy']
      exact H.monotone hx' hy' hxy
    · rw [radial, ite_eq_right (show y ∉ Ioo (0 : ℝ) 1 from fun hy => h hy.2)]
      exact radial_nonnegative H.gradient_nonneg d _
  · by_contra h
    have hm := H.gradient_mass
    rw [integral_undef h, mul_zero] at hm
    exact H.pos.ne hm
  · obtain ⟨ε,c,hε,hc,hpow⟩ := H.fractional
    refine ⟨min ε 1,c,by positivity,hc,?_⟩
    intro r hr
    have hp := hr.1
    have h₁ : r ∈ Ioo (0 : ℝ) 1 := ⟨hp,hr.2.trans_le (min_le_right _ _)⟩
    have hd : 1 ≤ d := by rcases H.dimension with rfl | rfl <;> decide
    have he : r ^ (-1 - β) = r ^ (d - 1) / r ^ ((d : ℝ) + β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hp, Nat.cast_sub hd, Nat.cast_one]
      congr 1
      ring
    rw [radial, ite_eq_left h₁, hpow _ ⟨hp,hr.2.trans_le (min_le_left _ _)⟩, he]
    ring

def ray (q : ℝ → ℝ) (s r : ℝ) : ℝ := q r * (1 - cos (s*r))

def cosineDefect (q : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r, ray q s r

lemma ray_nonneg (hq : Diffusion q 1) (s r : ℝ) : 0 ≤ ray q s r :=
  mul_nonneg (hq.nonnegative _) (sub_nonneg.mpr (cos_le_one _))

lemma ray_bound (hq : Diffusion q 1) (s r : ℝ) :
    ‖ray q s r‖ ≤ s ^ 2 / 2 * (r ^ 2 * q r) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (ray_nonneg hq s r)]
  calc
    _ ≤ q r * ((s*r)^2/2) := mul_le_mul_of_nonneg_left
      (by linarith [one_sub_sq_div_two_le_cos (x := s*r)]) (hq.nonnegative r)
    _ = _ := by ring

lemma ray_integrable (hq : Diffusion q 1) (s : ℝ) : Integrable (ray q s) := by
  have hm : Measurable (fun r => 1 - cos (s * r)) := by fun_prop
  exact (hq.integrable.const_mul (s^2/2)).mono'
    (hq.measurable.mul hm.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall (ray_bound hq s))

lemma cosineDefect_continuous (hq : Diffusion q 1) (t : ℝ) :
    Continuous (fun φ => cosineDefect q (t * cos φ)) := by
  apply continuous_of_dominated (F := fun φ => ray q (t * cos φ))
    (fun _ => (ray_integrable hq _).aestronglyMeasurable) _ (hq.integrable.const_mul (t^2/2))
  · exact Filter.Eventually.of_forall fun r => by unfold ray; fun_prop
  · intro φ
    refine Filter.Eventually.of_forall fun r => ?_
    have h₁ : (t * cos φ) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      simpa only [one_pow] using sq_le_sq.mpr (by simpa using abs_cos_le_one φ : |cos φ| ≤ |(1 : ℝ)|)
    exact (ray_bound hq _ _).trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (sq_nonneg _) (hq.nonnegative r)))

lemma sineTransform_continuous (hg : Gradient g β) (t : ℝ) :
    Continuous (fun φ => sineTransform g (t * cos φ)) := by
  apply continuous_of_dominated (F := fun φ => wave g (t * cos φ))
    (fun _ => (wave_integrable hg _).aestronglyMeasurable) _ (hg.moment.const_mul |t|)
  · exact Filter.Eventually.of_forall fun r => by unfold wave; fun_prop
  · intro φ
    refine Filter.Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs]
    have hnr : 0 ≤ r * g r := by
      by_cases hr : r ≤ 0
      · rw [hg.zero _ hr, mul_zero]
      exact mul_nonneg (le_of_not_ge hr) (hg.nonnegative r)
    exact (wave_bound hg _ _).trans <| mul_le_mul_of_nonneg_right
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hnr

def integrateAngle (d : ℕ) (F : ℝ → ℝ) :=
  angular d * ∫ φ in angles, weight d φ * F φ

def unitDiff (d : ℕ) (q : ℝ → ℝ) (t : ℝ) :=
  integrateAngle d (fun φ => cosineDefect q (t * cos φ))

def unitGrad (d : ℕ) (g : ℝ → ℝ) (t : ℝ) :=
  integrateAngle d (fun φ => cos φ * sineTransform g (t * cos φ))

/-- The unit-ball change of variable in (3.7), as used on p. 13. -/
def laplace (d : ℕ) (ω : ℝ → ℝ) (δ r : ℝ) :=
  unitDiff d (radial d ω) (δ * r) / δ ^ 2

/-- The unit-ball change of variable in (3.9), as used on p. 10. -/
def gradient (d : ℕ) (w : ℝ → ℝ) (δ r : ℝ) :=
  unitGrad d (radial d w) (δ * r) / δ

lemma integrable_angle {F : ℝ → ℝ} (hF : Continuous F) (d : ℕ) :
    IntegrableOn (fun φ => weight d φ * F φ) angles volume :=
  ((weight_continuous d).mul hF).continuousOn.integrableOn_compact isCompact_Icc

lemma integrateAngle_mono {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ φ ∈ angles, F φ ≤ G φ) (d : ℕ) : integrateAngle d F ≤ integrateAngle d G := by
  have hn (φ : ℝ) (hφ : φ ∈ angles) : 0 ≤ weight d φ :=
    (angle_nonneg hφ).2.trans (weight_min d φ)
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_angle hF d)
    (integrable_angle hG d) measurableSet_Icc
    (fun φ hφ => mul_le_mul_of_nonneg_left (h φ hφ) (hn φ hφ))) (angular_pos d).le

lemma integrateAngle_min {F : ℝ → ℝ} (hF : Continuous F)
    (hn : ∀ φ ∈ angles, 0 ≤ F φ) (d : ℕ) :
    angular d / (4 * π) * integrateAngle 3 F ≤ integrateAngle d F := by
  unfold integrateAngle
  rw [show angular 3 = 4*π by simp [angular], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_angle hF 3)
    (integrable_angle hF d) measurableSet_Icc
    (fun φ hφ => mul_le_mul_of_nonneg_right (by simpa [weight] using weight_min d φ)
      (hn φ hφ))) (angular_pos d).le

lemma unitDiff_three (q : ℝ → ℝ) (t : ℝ) :
    unitDiff 3 q t = diffusionSymbol q t := by
  unfold unitDiff diffusionSymbol integrateAngle
  rw [show angular 3 = 4*π by simp [angular]]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun φ => ?_
  simp only [cosineDefect, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  simp [weight, integrand, diffusionIntegrand, ray, mul_assoc, mul_left_comm, mul_comm]

lemma unitGrad_three (g : ℝ → ℝ) (t : ℝ) :
    unitGrad 3 g t = gradientSymbol g t := by
  simp [unitGrad, gradientSymbol, integrateAngle, gradientIntegrand, weight, angular,
    mul_assoc, mul_left_comm, mul_comm]

lemma unitDiff_compare (hq : Diffusion q 1) (d : ℕ) (t : ℝ) :
    angular d / (4 * π) * diffusionSymbol q t ≤ unitDiff d q t := by
  rw [← unitDiff_three]
  exact integrateAngle_min (cosineDefect_continuous hq t)
    (fun _ _ => integral_nonneg (ray_nonneg hq _)) d

lemma unitGrad_compare (hg : Gradient g β) (d : ℕ) (ht : 0 ≤ t) :
    angular d / (4 * π) * gradientSymbol g t ≤ unitGrad d g t := by
  rw [← unitGrad_three]
  exact integrateAngle_min (continuous_cos.mul (sineTransform_continuous hg t))
    (fun _ hφ => mul_nonneg (angle_nonneg hφ).1
      (sine_nonneg hg (mul_nonneg ht (angle_nonneg hφ).1))) d

#print axioms Data.diffusion
#print axioms Data.gradient
#print axioms angular_area
#print axioms unitDiff_compare
#print axioms unitGrad_compare

end NonLocalLib.Application.N9.LocalLimit

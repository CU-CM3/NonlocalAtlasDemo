module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated sector integrals in time discretization

The two oriented rays are combined after parametrization by their radius.
An arc at radius 1/t is parametrized by its polar angle. Jacobians and
normalizing factors are part of the integrands. We work with Bochner
integrals and require strong measurability. Neither analyticity nor a
deformation of the original path is inferred from the norm estimates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SectorIntegral
open Real MeasureTheory Set

/-- A pair of already parametrized Banach-space integrands. -/
structure SectorPart (E : Type*) where
  ray : ℝ → E
  arc : ℝ → E

/-- Positive damping, positive time and step, and the truncation radius.
In the usual sector one can use c = -cos θ and R = π/(τ sin θ). -/
structure Geometry (c θ t τ R : ℝ) : Prop where
  damping : 0 < c
  angle : 0 ≤ θ
  time : 0 < t
  step : 0 < τ
  cutoff : 1 ≤ R * τ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c θ t τ R q M : ℝ} {k : ℕ} {z : SectorPart E}

def SectorPart.value (z : SectorPart E) (θ : ℝ) : E :=
  (∫ r in Ioi 0, z.ray r) + ∫ ψ in Icc (-θ) θ, z.arc ψ

/-- Bounds below and above the truncation radius. The high-frequency
term has no explicit step size. The gain of k powers follows from Rτ ≥ 1.
The exponent q is unrestricted, including zero and negative values. -/
structure Controlled (z : SectorPart E) (c θ t τ R q M : ℝ) (k : ℕ) : Prop where
  scale : 0 ≤ M
  measRay : AEStronglyMeasurable z.ray (volume.restrict (Ioi 0))
  measArc : AEStronglyMeasurable z.arc (volume.restrict (Icc (-θ) θ))
  below : ∀ r : ℝ, 0 < r → r < t⁻¹ → z.ray r = 0
  inner : ∀ r : ℝ, t⁻¹ ≤ r → r ≤ R →
    ‖z.ray r‖ ≤ τ^k * M * (r ^ (q-1) * exp (-(c*t)*r))
  outer : ∀ r : ℝ, t⁻¹ ≤ r → R < r →
    ‖z.ray r‖ ≤ M * (r ^ (q-1-(k:ℝ)) * exp (-(c*t)*r))
  circle : ∀ ψ ∈ Icc (-θ) θ, ‖z.arc ψ‖ ≤ τ^k * M * (t ^ (-q) * exp (cos ψ))

def factor (c θ q : ℝ) : ℝ :=
  c ^ (-max q 1) * Gamma (max q 1) + 2 * θ * exp 1

theorem factor_nonneg (hc : 0 < c) (hθ : 0 ≤ θ) (q : ℝ) : 0 ≤ factor c θ q :=
  add_nonneg (mul_nonneg (rpow_nonneg hc.le _)
    (Gamma_pos_of_pos (zero_lt_one.trans_le (le_max_right q 1))).le)
    (mul_nonneg (mul_nonneg (by norm_num) hθ) (exp_pos _).le)

omit [NormedSpace ℝ E] in
theorem Controlled.ray_bound (h : Controlled z c θ t τ R q M k)
    (g : Geometry c θ t τ R) (r : ℝ) (hr : 0 < r) :
    ‖z.ray r‖ ≤ τ^k * M * t ^ (max q 1 - q) *
      (r ^ (max q 1 - 1) * exp (-(c*t)*r)) := by
  have ht := g.time
  have hs := g.step
  have hm := h.scale
  by_cases hr' : r < t⁻¹
  · rw [h.below _ hr hr', norm_zero]
    positivity
  have hl := le_of_not_gt hr'
  have hw : ‖z.ray r‖ ≤ τ^k * M * (r ^ (q-1) * exp (-(c*t)*r)) := by
    rcases le_or_gt r R with hR | hR
    · exact h.inner r hl hR
    refine (h.outer r hl hR).trans ?_
    have hi : r⁻¹ ≤ τ := (inv_le_iff_one_le_mul₀ hr).mpr
      ((g.cutoff.trans (mul_le_mul_of_nonneg_right hR.le hs.le)).trans_eq (mul_comm _ _))
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hi k
    rw [rpow_sub hr, rpow_natCast, div_eq_mul_inv, ← inv_pow]
    calc
      _ ≤ M * (r ^ (q-1) * τ^k * exp (-(c*t)*r)) := by gcongr
      _ = _ := by ring
  have hshift : r ^ (q - max q 1) ≤ t ^ (max q 1 - q) := by
    refine (rpow_le_rpow_of_nonpos (inv_pos.mpr ht) hl
      (sub_nonpos.mpr (le_max_left q 1))).trans_eq ?_
    rw [inv_rpow ht.le, ← rpow_neg ht.le, neg_sub]
  refine hw.trans ?_
  calc
    _ = τ^k * M * r ^ (q - max q 1) * (r ^ (max q 1 - 1) * exp (-(c*t)*r)) := by
      rw [show q - 1 = (q - max q 1) + (max q 1 - 1) by ring, rpow_add hr]
      ring
    _ ≤ _ := by gcongr

omit [NormedSpace ℝ E] in
theorem Controlled.arc_bound (h : Controlled z c θ t τ R q M k)
    (g : Geometry c θ t τ R) (ψ : ℝ) (hψ : ψ ∈ Icc (-θ) θ) :
    ‖z.arc ψ‖ ≤ τ^k * M * (t ^ (-q) * exp 1) := by
  refine (h.circle ψ hψ).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (cos_le_one ψ)) (rpow_nonneg g.time.le _))
    (mul_nonneg (pow_nonneg g.step.le _) h.scale)

theorem Controlled.estimate (h : Controlled z c θ t τ R q M k)
    (g : Geometry c θ t τ R) :
    IntegrableOn z.ray (Ioi 0) ∧ IntegrableOn z.arc (Icc (-θ) θ) ∧
      ‖z.value θ‖ ≤ τ^k * (factor c θ q * (t ^ (-q) * M)) := by
  have ht := g.time
  have hc := g.damping
  have hθ := g.angle
  have hp : -1 < max q 1 - 1 := by linarith [le_max_right q (1:ℝ)]
  let m := τ^k * M * t ^ (max q 1 - q)
  let b := fun r => r ^ (max q 1 - 1) * exp (-(c*t)*r)
  have hb : IntegrableOn b (Ioi 0) := by
    simpa only [b, rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hp zero_lt_one (mul_pos hc ht)
  have he : (∫ r in Ioi 0, b r) = (c*t) ^ (-max q 1) * Gamma (max q 1) := by
    simpa only [b, rpow_one, sub_add_cancel, div_one, mul_one] using
      integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hp (mul_pos hc ht)
  have hm := Integrable.const_mul (f := b) (μ := volume.restrict (Ioi 0)) hb m
  have hr : ∀ᵐ r ∂volume.restrict (Ioi 0), ‖z.ray r‖ ≤ m * b r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using h.ray_bound g r hr
  have ha : ∀ᵐ x ∂volume.restrict (Icc (-θ) θ), ‖z.arc x‖ ≤ τ^k * M * (t ^ (-q) * exp 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using h.arc_bound g x hx
  refine ⟨hm.mono' h.measRay hr, (integrable_const _).mono' h.measArc ha, ?_⟩
  have hi := norm_integral_le_of_norm_le hm hr
  rw [integral_const_mul, he, mul_rpow hc.le ht.le] at hi
  have hj := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (measure_Icc_lt_top (a := -θ) (b := θ)) (h.arc_bound g)
  rw [Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ θ - -θ)] at hj
  refine (norm_add_le _ _).trans ((add_le_add hi hj).trans_eq ?_)
  have hid : t ^ (max q 1 - q) * t ^ (-max q 1) = t ^ (-q) := by
    rw [← rpow_add ht, show max q 1 - q + -max q 1 = -q by ring]
  unfold m factor
  rw [show τ^k * M * t ^ (max q 1 - q) *
        (c ^ (-max q 1) * t ^ (-max q 1) * Gamma (max q 1)) =
      τ^k * M * (t ^ (max q 1 - q) * t ^ (-max q 1)) *
        (c ^ (-max q 1) * Gamma (max q 1)) by ring, hid]
  ring

theorem Controlled.bound (h : Controlled z c θ t τ R q M k)
    (g : Geometry c θ t τ R) :
    ‖z.value θ‖ ≤ τ^k * (factor c θ q * (t ^ (-q) * M)) :=
  (h.estimate g).2.2

end NonLocalLib.Kernel.SectorIntegral

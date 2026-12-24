module

public import NonLocalLib.Application.C9Reconstruction
public import NonLocalLib.Application.C10Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

/-- Scalar Riesz kernel of order s, with the normalization on p. 2. -/
def kernelI (s : ℝ) (z : R) := gammaRiesz n s * ‖z‖ ^ (s - (n:ℝ))

theorem kernelI_eq [NeZero n] (lt : s < 1) (z : R) :
    kernelI s z = factor n (1-s) * C10.Inversion.riesz (1-s) z := by
  have h := factor_eq (n:=n) (sub_pos.mpr lt)
  rw [sub_sub_cancel] at h
  rw [kernelI,h,C10.Inversion.riesz,show 1-(n:ℝ)-(1-s) = s-(n:ℝ) by ring]

theorem kernelI_int [NeZero n] (hs : 0 < s) (lt : s < 1) {f : R → ℂ}
    (hi : Integrable f) (hc : Continuous f) {B} (hb : ∀ x, ‖f x‖ ≤ B) (x : R) :
    Integrable (fun z => (kernelI s z : ℂ) * f (x-z)) := by
  simp only [kernelI_eq lt,Complex.ofReal_mul,mul_assoc]
  apply Integrable.const_mul
  have h : Integrable (fun z => f (x-z)) := by
    simpa only [sub_eq_add_neg] using (hi.comp_add_left x).comp_neg
  refine (((smallInt (n:=n) (s:=1-s) (by linarith)).mul_const B).add
    h.norm).mono' (by apply Measurable.aestronglyMeasurable; unfold C10.Inversion.riesz; fun_prop) ?_
  filter_upwards with z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rieszPos _ _)]
  refine (mul_le_mul_of_nonneg_right (smallBound (sub_pos.mpr lt) z) (norm_nonneg _)).trans ?_
  rw [add_mul,one_mul]
  have hp : 0 ≤ smallPart (1-s) n z := indicator_nonneg (fun _ _ => rieszPos _ _) _
  exact add_le_add (mul_le_mul_of_nonneg_left (hb _) hp) le_rfl

theorem gaussian_transfer {t : ℝ} (ht : 0 < t) {F : R → ℂ}
    (hi : Integrable F) (x : R) :
    (∫ z, G t z * 𝓕⁻ F (x-z)) =
      (amplitude n t : ℂ) * ∫ ξ, G t⁻¹ ξ * (phase (-x) ξ * F ξ) := by
  have e (z : R) : 𝓕⁻ F (x-z) = 𝓕 (fun ξ => phase (-x) ξ * F ξ) z := by
    rw [Real.fourierInv_eq_fourier_neg,← phaseIntegral,← phaseIntegral]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [← mul_assoc,phaseNegative,phaseNegative,phase,inner_sub_right,sub_eq_add_neg,
      add_comm,AddChar.map_add_eq_mul,Circle.coe_mul]
  simp_rw [e]
  rw [← flipPair (integrableG n ht) (phaseInt (-x) hi),fourierG n ht]
  simp only [mul_assoc,integral_const_mul]

theorem kernel_transfer [NeZero n] (hs : 0 < s) (lt : s < 1) {F : R → ℂ}
    (hi : Integrable F) (x : R)
    (m : Measurable (fun z => 𝓕⁻ F (x-z)))
    (a : Integrable (fun z => (kernelI s z : ℂ) * 𝓕⁻ F (x-z)))
    (b : Integrable (fun z => (dual (1-s) ‖z‖ : ℂ) * (phase (-x) z * F z)))
    (f : Measurable F) :
    (2*π : ℂ) * (∫ z, (kernelI s z : ℂ) * 𝓕⁻ F (x-z)) =
      ∫ ξ, (dual (1-s) ‖ξ‖ : ℂ) * (phase (-x) ξ * F ξ) := by
  have p := sub_pos.mpr lt
  have q : 1-s < 1 := by linarith
  have hp (t : ℝ) (ht : 0 < t) : 0 < heatMass n (1-s) t :=
    div_pos (massPos n q ht) (by positivity)
  have hh (z : R) (hz : z ≠ 0) : 0 < kernelI s z := by
    rw [kernelI_eq lt,factor,C10.Inversion.riesz]
    exact mul_pos (div_pos (normPos n (by linarith) q) (denomPos p))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)
  have he (z : R) (hz : z ≠ 0) :
      (∫ t in Ioi (0:ℝ), heatMass n (1-s) t * heat t z) = kernelI s z := by
    rw [heatMassValue p hz,kernelI_eq lt]
  rw [exchange (by unfold heatMass mass; fun_prop) measurable_id hp m a hh he,
    ← integral_const_mul,dualExchange (b:=fun z => phase (-x) z * F z) q ((phaseContinuous _).measurable.mul f) b]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  change (2*π : ℂ) * ((heatMass n (1-s) t : ℂ) * (∫ z, G t z * 𝓕⁻ F (x-z))) = _
  rw [gaussian_transfer ht hi]
  simp only [G]
  have e : 2*π * heatMass n (1-s) t * amplitude n t = mass n (1-s) t * scale n t := by
    unfold heatMass scale amplitude
    rw [Real.rpow_sub_one ht.ne']
    field_simp
  rw [← e]
  push_cast
  ring

theorem cancels (s : ℝ) (x : R) (u : R → ℝ) {ξ : R} (h : ξ ≠ 0) :
    (dual (1-s) ‖ξ‖ : ℂ) * (phase (-x) ξ * radialSource s u ξ) =
      (2*π : ℂ) * (phase (-x) ξ * 𝓕 (toC u) ξ) := by
  have q : dual (1-s) ‖ξ‖ * (2*π*‖ξ‖)^s = 2*π := by
    rw [dual,Real.mul_rpow (by positivity) (norm_nonneg _),mul_mul_mul_comm,
      ← Real.rpow_add (by positivity),← Real.rpow_add (norm_pos_iff.mpr h),sub_add_cancel,
      show 1-s-1+s = 0 by ring,Real.rpow_one,Real.rpow_zero,mul_one]
  have eq := congrArg Complex.ofReal q
  push_cast at eq
  rw [radialSource,← eq]
  ring

-- claim: C9-t1-12@1
/-- Theorem 1.12 (pp. 8 and 18), arXiv:1403.7942v2. The p parameter
is unused by the identity. Each Riesz transform uses the stated
−i ξⱼ/|ξ| multiplier applied to the actual weak derivative. The
normalized Riesz potential of their sum converges absolutely and
recovers u at every point. -/
theorem reconstruction [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) :
    (∀ j, Integrable (transformed s u j)) ∧
    Integrable (contractedRiesz s u) ∧
    ∀ x : R, Integrable (fun z => (kernelI s z : ℂ) * contractedRiesz s u (x-z)) ∧
      (∫ z, (kernelI s z : ℂ) * contractedRiesz s u (x-z)) = (u x : ℂ) := by
  obtain ⟨a,e⟩ := inverse_radial hs lt d c
  obtain ⟨p,q,B,b⟩ := contraction_int hs lt d c
  refine ⟨transformed_int hs lt d c,p,fun x => ?_⟩
  have g := kernelI_int hs lt p q b x
  refine ⟨g,?_⟩
  rw [e] at g q ⊢
  have h : Integrable (toC u) := (d.continuous.integrable_of_hasCompactSupport c).ofReal
  have m : Measurable (radialSource s u) := by
    unfold radialSource
    exact (by fun_prop : Measurable (fun ξ : R => (((2*π*‖ξ‖)^s : ℝ) : ℂ))).mul
      (continuousTransform h).measurable
  have er : (fun ξ => (dual (1-s) ‖ξ‖ : ℂ) * (phase (-x) ξ * radialSource s u ξ)) =ᵐ[volume]
      fun ξ => (2*π : ℂ) * (phase (-x) ξ * 𝓕 (toC u) ξ) := by
    filter_upwards [nonzero] with ξ hξ
    exact cancels s x u hξ
  have i := (origin d c).1
  apply mul_left_cancel₀ (show (2*π:ℂ) ≠ 0 by exact_mod_cast (show 2*π ≠ 0 by positivity))
  rw [kernel_transfer hs lt a x (q.comp (continuous_const.sub continuous_id)).measurable g
    (((phaseInt (-x) i).const_mul _).congr er.symm) m,integral_congr_ae er,
    integral_const_mul,phaseIntegral,← Real.fourierInv_eq_fourier_neg]
  exact congrArg _ (h.fourierInv_fourier_eq i d.continuous.ofReal.continuousAt)

#print axioms reconstruction

end NonLocalLib.Application.C9

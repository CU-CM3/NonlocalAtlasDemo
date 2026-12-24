module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10RoundTwoRecovery
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

/-- The scale t is the precision in the Fourier-normalized Gaussian. -/
def heat (t : ℝ) (z : Space n) := Real.exp (-(π * t) * ‖z‖ ^ 2)

def order (n : ℕ) (s : ℝ) := ((n:ℝ) + s + 1) / 2

def half (s : ℝ) := (1 - s) / 2

def coeff (s : ℝ) := (2 * π)^s * π^(half s) / Real.Gamma (half s)

def mass (n : ℕ) (s t : ℝ) := coeff s * t^(order n s - 1)

def scale (n : ℕ) (t : ℝ) := t^(-(n:ℝ)/2 - 1)

def direct (n : ℕ) (s r : ℝ) := normalization n s * r^(-(n:ℝ)-1-s)

def dual (s r : ℝ) := (2*π)^s * r^(s-1)

theorem normPos (n : ℕ) (hs : -1 < s) (hs' : s < 1) : 0 < normalization n s := by
  unfold normalization
  have h : 0 ≤ (n:ℝ) := by positivity
  exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

theorem massPos (n : ℕ) (hs : s < 1) (ht : 0 < t) : 0 < mass n s t := by
  have hp : 0 < Real.Gamma (half s) := Real.Gamma_pos_of_pos (by unfold half; linarith)
  unfold mass coeff
  positivity

theorem kernelDirect (s : ℝ) (z : Space n) :
    kernel (normalization n s) s z = direct n s ‖z‖ • z := by
  by_cases hz : z = 0
  · simp [hz,kernel]
  simp only [kernel,weight,Space,finrank_euclideanSpace_fin,smul_smul,direct]
  rw [mul_assoc,← Real.rpow_neg_one,← Real.rpow_add (norm_pos_iff.mpr hz)]
  congr 3
  ring

theorem recoveryDirect (s : ℝ) (z : Space n) :
    normalization n (-s) • recoveryKernel s z = direct n (-s) ‖z‖ • z := by
  simp [recoveryKernel,direct,smul_smul]

theorem laplaceValue (a : ℝ) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t^(a-1) * Real.exp (-(π*t) * r^2)) =
      π^(-a) * r^(-2*a) * Real.Gamma a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (show 0 < π*r^2 by positivity)
  have he (t : ℝ) : -(π*t) * r^2 = -(π*r^2*t) := by ring
  simp only [he]
  rw [h,one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  have he' : (r^2)^(-a) = r^(-2*a) := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  rw [he']

theorem directValue (hs : -1 < s) {z : Space n} (hz : z ≠ 0) :
    (∫ t : ℝ in Ioi 0, mass n s t * heat t z) = direct n s ‖z‖ := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have ha : 0 < order n s := by unfold order; linarith
  have h := laplaceValue _ ha (norm_pos_iff.mpr hz)
  unfold mass heat
  simp only [mul_assoc]
  rw [integral_const_mul]
  simp only [mul_assoc] at h
  rw [h]
  have ha' : -2*order n s = -(n:ℝ)-1-s := by unfold order; ring
  have he : s + half s + -order n s = -(n:ℝ)/2 := by unfold half order; ring
  rw [ha']
  unfold direct normalization coeff
  rw [Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = 2^s * (π^s * π^(half s) * π^(-order n s)) * Real.Gamma (order n s) /
        Real.Gamma (half s) * ‖z‖^(-(n:ℝ)-1-s) := by ring
    _ = _ := by
      rw [← Real.rpow_add Real.pi_pos,← Real.rpow_add Real.pi_pos,he]
      rfl

#print axioms directValue

theorem dualValue (hs : s < 1) {ξ : Space n} (hξ : ξ ≠ 0) :
    (∫ t : ℝ in Ioi 0, mass n s t * scale n t * heat t⁻¹ ξ) = dual s ‖ξ‖ := by
  have ha : 0 < half s := by unfold half; linarith
  have h := laplaceValue _ ha (norm_pos_iff.mpr hξ)
  let g := fun t : ℝ => t^(half s-1) * heat t ξ
  calc
    _ = coeff s * ∫ t : ℝ in Ioi 0, g t := by
      rw [← integral_comp_rpow_Ioi g (by norm_num : (-1:ℝ) ≠ 0),← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      simp only [g,mass,scale,smul_eq_mul,abs_neg,abs_one,one_mul,Real.rpow_neg_one,
        Real.inv_rpow ht'.le,← Real.rpow_neg ht'.le]
      have he : order n s - 1 + (-(n:ℝ)/2 - 1) = -1 - 1 + -(half s - 1) := by
        unfold order half
        ring
      rw [mul_assoc (coeff s),← Real.rpow_add ht',he,
        Real.rpow_add ht' (-1-1) (-(half s - 1))]
      ring
    _ = _ := by
      change coeff s * (∫ t : ℝ in Ioi 0, t^(half s-1) * Real.exp (-(π*t) * ‖ξ‖^2)) = _
      rw [h,show -2 * half s = s-1 by unfold half; ring,Real.rpow_neg Real.pi_pos.le]
      have hg := (Real.Gamma_pos_of_pos ha).ne'
      have hp := (Real.rpow_pos_of_pos Real.pi_pos (half s)).ne'
      unfold coeff dual
      field_simp

#print axioms dualValue

theorem dualProduct (s : ℝ) {r : ℝ} (hr : 0 < r) :
    dual (-s) r * dual s r * r^2 = 1 := by
  unfold dual
  have h : 0 < 2*π := by positivity
  calc
    _ = ((2*π)^(-s) * (2*π)^s) * (r^(-s-1) * r^(s-1) * r^(2:ℝ)) := by
        rw [Real.rpow_two]
        ring
    _ = 1 := by
      rw [← Real.rpow_add h,← Real.rpow_add hr,← Real.rpow_add hr,
        neg_add_cancel,show -s-1+(s-1)+2=0 by ring, Real.rpow_zero,Real.rpow_zero,one_mul]

theorem nonzero [NeZero n] : ∀ᵐ z : Space n, z ≠ 0 := by
  rw [ae_iff]
  simp

/-- Positive Laplace weights justify exchanging scales against any
absolutely integrable complex pairing, even for an unbounded symbol. -/
theorem exchange [NeZero n] {w g : ℝ → ℝ} {H : Space n → ℝ} {b : Space n → ℂ}
    (hw : Measurable w) (hg : Measurable g) (hp : ∀ t, 0 < t → 0 < w t)
    (hb : Measurable b) (hi : Integrable (fun z => (H z : ℂ) * b z))
    (hh : ∀ z, z ≠ 0 → 0 < H z)
    (he : ∀ z, z ≠ 0 → (∫ t in Ioi (0:ℝ), w t * heat (g t) z) = H z) :
    (∫ z, (H z : ℂ) * b z) =
      ∫ t in Ioi (0:ℝ), (w t : ℂ) * ∫ z, (heat (g t) z : ℂ) * b z := by
  let P := fun (z : Space n) t => w t * heat (g t) z
  let F := fun z t => (P z t : ℂ) * b z
  let μ := volume.restrict (Ioi (0:ℝ))
  have hmf : Measurable (Function.uncurry F) := by
    unfold F P heat Function.uncurry
    fun_prop
  have hfi : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (integrable_prod_iff hmf.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [nonzero] with z hz
      have hP : Integrable (P z) μ := by
        by_contra h
        exact (hh z hz).ne' ((he z hz).symm.trans (integral_undef h))
      exact hP.ofReal.mul_const (b z)
    · apply hi.norm.congr
      filter_upwards [nonzero] with z hz
      have he' : (∫ t, ‖F z t‖ ∂μ) = ∫ t, P z t * ‖b z‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hP : 0 ≤ P z t := mul_nonneg (hp t ht).le (Real.exp_pos _).le
        simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg hP]
      change ‖(H z : ℂ) * b z‖ = ∫ t, ‖F z t‖ ∂μ
      rw [he',integral_mul_const,show (∫ t, P z t ∂μ) = H z from he z hz,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (hh z hz).le]
  refine (integral_congr_ae (g:=fun z => ∫ t, F z t ∂μ) ?_).trans
    ((integral_integral_swap hfi).trans ?_)
  · filter_upwards [nonzero] with z hz
    simp only [F,integral_mul_const,integral_complex_ofReal]
    rw [show (∫ t, P z t ∂μ) = H z from he z hz]
  · apply integral_congr_ae
    filter_upwards with t
    simp only [F,P,Complex.ofReal_mul,mul_assoc,integral_const_mul]

#print axioms exchange

theorem directExchange [NeZero n] (hs : -1 < s) (hs' : s < 1)
    {b : Space n → ℂ} (hb : Measurable b)
    (hi : Integrable (fun z => (direct n s ‖z‖ : ℂ) * b z)) :
    (∫ z, (direct n s ‖z‖ : ℂ) * b z) =
      ∫ t : ℝ in Ioi 0, (mass n s t : ℂ) * ∫ z, (heat t z : ℂ) * b z := by
  refine exchange (w:=mass n s) (g:=id) (by unfold mass; fun_prop) measurable_id
    (fun t => massPos n hs') hb hi ?_ (fun _ => directValue hs)
  intro z hz
  exact mul_pos (normPos n hs hs') (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)

theorem dualExchange [NeZero n] (hs : s < 1)
    {b : Space n → ℂ} (hb : Measurable b)
    (hi : Integrable (fun z => (dual s ‖z‖ : ℂ) * b z)) :
    (∫ z, (dual s ‖z‖ : ℂ) * b z) =
      ∫ t : ℝ in Ioi 0, ((mass n s t * scale n t : ℝ) : ℂ) *
        ∫ z, (heat t⁻¹ z : ℂ) * b z := by
  refine exchange (w:=fun t => mass n s t * scale n t) (g:=fun t => t⁻¹)
    (by unfold mass scale; fun_prop) (by fun_prop)
    (fun t ht => mul_pos (massPos n hs ht) (Real.rpow_pos_of_pos ht _))
    hb hi ?_ (fun _ => dualValue hs)
  intro z hz
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)

#print axioms directExchange
#print axioms dualExchange

end Inversion

end NonLocalLib.Application.C10

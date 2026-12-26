module

public import NonLocalLib.Application.E6VariationRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A local estimate uniform in the order of diffusion

Average over a ball centred at a nearby point. The variance at x is bounded
by r^s times the energy of all jumps out of x, uniformly for σ ≥ s > 0.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

def avg (w : E → ℝ) (z : E) (r : ℝ) :=
  (∫ y in closedBall z r, w y) / volume.real (closedBall z r)

def row (σ : ℝ) (w : E → ℝ) (x : E) := ∫ y, form σ w w (x,y)

def scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s r : ℝ) :=
  (2:ℝ) ^ exponent E s / unitVol (volume : Measure E) * r ^ s

omit [Nontrivial E] in
theorem vol_pos (z : E) (hr : 0 < r) : 0 < volume.real (closedBall z r) := by
  rw [Measure.addHaar_real_closedBall volume z hr.le]
  exact mul_pos (pow_pos hr _) (unit_pos volume)

omit [Nontrivial E] in
theorem scale_pos (s : ℝ) (hr : 0 < r) : 0 < scale E s r :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (unit_pos volume))
    (Real.rpow_pos_of_pos hr _)

omit [Nontrivial E] in
theorem scale_eq (s : ℝ) (z : E) (hr : 0 < r) :
    scale E s r * volume.real (closedBall z r) = (2*r)^exponent E s := by
  rw [Measure.addHaar_real_closedBall volume z hr.le,scale,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  have h := (unit_pos (volume : Measure E)).ne'
  change (2:ℝ)^exponent E s / unitVol volume * r^s *
    (r^finrank ℝ E * unitVol (volume : Measure E)) = _
  rw [show r ^ exponent E s = r^finrank ℝ E * r^s by
    rw [exponent,Real.rpow_add hr,Real.rpow_natCast]]
  field_simp

omit [Nontrivial E] in
theorem avg_bound (hw : ∀ᵐ x, |w x| ≤ B) (z : E) (hr : 0 < r) : |avg w z r| ≤ B := by
  rw [avg,abs_div,abs_of_pos (vol_pos z hr),div_le_iff₀ (vol_pos z hr),← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top
    (ae_restrict_of_ae hw)

omit [Nontrivial E] in
theorem row_nn (σ : ℝ) (w : E → ℝ) (x : E) : 0 ≤ row σ w x :=
  integral_nonneg (fun _ => form_nonneg _ _)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem osc_point (hs : 0 < s) (hσ : s ≤ σ) (hr : r ≤ 1)
    (x y : E) (hxy : dist x y ≤ r) (w : E → ℝ) :
    (w x-w y)^2 ≤ r^exponent E s * form σ w w (x,y) := by
  by_cases h : x = y
  · subst y
    simp [form]
  have hn := norm_sub_pos_iff.mpr h
  rw [dist_eq_norm] at hxy
  have h₁ := Real.rpow_le_rpow hn.le hxy (by unfold exponent; positivity : 0 ≤ exponent E s)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hn (hxy.trans hr)
    (neg_le_neg (add_le_add_right hσ (finrank ℝ E:ℝ)))
  have h₃ : 1 ≤ r^exponent E s * kernel σ (x,y) := by
    apply le_trans _ (mul_le_mul h₁ h₂ (rad_nn _ _) (Real.rpow_nonneg (hn.le.trans hxy) _))
    rw [← Real.rpow_add hn,exponent,add_neg_cancel,Real.rpow_zero]
  calc
    _ ≤ (w x-w y)^2 * (r^exponent E s * kernel σ (x,y)) :=
      le_mul_of_one_le_right (sq_nonneg _) h₃
    _ = _ := by unfold form; dsimp only; ring

omit [Nontrivial E] in
theorem osc_row (hs : 0 < s) (hσ : s ≤ σ) (hr : 0 < r) (hr' : 2*r ≤ 1)
    (hw : Measurable w) (hb : ∀ᵐ x, |w x| ≤ B) (x z : E)
    (hx : x ∈ ball z r) (hi : Integrable (fun y => form σ w w (x,y))) :
    (w x - avg w z r)^2 ≤ scale E s r * row σ w x := by
  let A := w x - avg w z r
  let D := (2*r)^exponent E s
  let C := closedBall z r
  have hu : IntegrableOn w C :=
    IntegrableOn.of_bound measure_closedBall_lt_top hw.aestronglyMeasurable B (ae_restrict_of_ae hb)
  have hc : ∀ t : ℝ, IntegrableOn (fun _ => t) C := fun _ =>
    integrableOn_const measure_closedBall_lt_top.ne
  have he : IntegrableOn (fun y => w x - w y) C := (hc _).sub hu
  have h₁ : (∫ y in C, 2*A*(w x-w y) - A^2) ≤ ∫ y in C, D * form σ w w (x,y) := by
    apply integral_mono_ae ((he.const_mul (2*A)).sub (hc _)) (hi.integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem (s := C) measurableSet_closedBall] with y hy
    have hxy := (dist_triangle x z y).trans
      (add_le_add (mem_ball.mp hx).le (show dist z y ≤ r by rw [dist_comm]; exact mem_closedBall.mp hy))
    rw [← two_mul] at hxy
    apply le_trans _ (osc_point hs hσ hr' x y hxy w)
    dsimp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (w x - w y - A)]
  have h₂ := setIntegral_le_integral (s := C) (hi.const_mul D)
    (Eventually.of_forall fun y => mul_nonneg
      (Real.rpow_nonneg (by positivity : 0 ≤ 2*r) _) (form_nonneg _ _))
  have h₃ := h₁.trans h₂
  rw [integral_sub (he.const_mul (2*A)) (hc _),integral_const_mul,integral_sub (hc _) hu,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,integral_const_mul] at h₃
  have hp : 0 < volume.real C := vol_pos z hr
  have ha : volume.real C * w x - ∫ y in C, w y = volume.real C * A := by
    change _ = volume.real C * (w x - (∫ y in C, w y)/volume.real C)
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  rw [ha] at h₃
  apply le_of_mul_le_mul_left _ hp
  change volume.real C * A^2 ≤ volume.real C * (scale E s r * row σ w x)
  rw [← mul_assoc,mul_comm (volume.real C) (scale E s r),scale_eq s z hr]
  change _ ≤ D * row σ w x
  exact le_trans (by ring_nf; exact le_rfl) h₃

end Variation

end Spectral

end NonLocalLib.Application.E6Continue

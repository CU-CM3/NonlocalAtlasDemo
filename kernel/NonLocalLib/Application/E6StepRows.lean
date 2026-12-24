module

public import NonLocalLib.Application.E6StepCut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Coercivity on the active rows of a saturated level test

Use the capped amplitude min(|u|, b) in the ball argument. On a row
where the test is nonzero this amplitude equals b. Points below half
that amplitude give a pressure gap and their level test vanishes.

The auxiliary density is used only to apply the local row inequality.
On inactive rows its value is immaterial and is chosen to satisfy the
elementary lower-bound hypothesis. It is never integrated on such rows.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepRows
open Set MeasureTheory Filter Real Module E5Tests E6StepMoment E6StepCut
open E6Coercivity E6Dissipation E12Energy E6Conservation E6MildTests
open NonLocalLib.Kernel ImplicitFlow
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {m b σ c p d J : ℝ}

def work (u : E → ℝ) (σ c m b : ℝ) (z : E × E) :=
  c * form σ (pressure m ∘ u) (response m b ∘ u) z

def truncated (u : E → ℝ) (b : ℝ) (x : E) := min |u x| b

def scaled (u : E → ℝ) (σ c m b d : ℝ) (z : E × E) :=
  if response m b (u z.1) = 0 then
    |truncated u b z.1|^d * (k m * c) * kernel σ z
  else (b^(d-m) / |response m b (u z.1)|) * work u σ c m b z

theorem work_nonneg (hc : 0 < c) (u : E → ℝ) (σ m b : ℝ) (z : E × E) :
    0 ≤ work u σ c m b z :=
  mul_nonneg hc.le (mul_nonneg (response_nonneg _ _ _ _) (rad_nn _ _))

theorem scaled_lower (hc : 0 < c) (hm : 0 < m) (hb : 0 < b)
    (u : E → ℝ) (σ d : ℝ) :
    Lower (truncated u b) (scaled u σ c m b d) d σ (k m*c)⁻¹ := by
  have hk := k_pos hm
  constructor
  · intro z
    unfold scaled
    split
    · exact mul_nonneg (by positivity) (rad_nn _ _)
    exact mul_nonneg (by positivity) (work_nonneg hc _ _ _ _ _)
  intro x y hxy
  have hne : x ≠ y := by
    intro he
    rw [he] at hxy
    linarith only [hxy,abs_nonneg (truncated u b y)]
  have hd := norm_sub_pos_iff.mpr hne
  have hn : 0 < ‖x-y‖^((finrank ℝ E:ℝ)+σ) := rpow_pos_of_pos hd _
  by_cases hx : response m b (u x) = 0
  · simp only [scaled,hx,ite_true,kernel,radial,rpow_neg hd.le]
    exact le_of_eq (by field_simp)
  have h₁ := not_le.mp (mt (response_zero hm hb (u x)).mpr hx)
  have ht : |truncated u b x| = b := by
    rw [truncated,min_eq_right h₁.le,abs_of_pos hb]
  rw [ht] at hxy ⊢
  have hy : |u y| < b/2 := by
    have ht' : 0 ≤ min |u y| b := le_min (abs_nonneg _) hb.le
    rw [truncated,abs_of_nonneg ht'] at hxy
    exact (min_lt_iff.mp hxy).resolve_right (by linarith)
  have hg := response_gap hm hb h₁ hy
  have hψ := abs_pos.mpr hx
  have hh : b^d = (k m*c)⁻¹ * ‖x-y‖^((finrank ℝ E:ℝ)+σ) *
      (b^(d-m) / |response m b (u x)| *
        (c*((k m*b^m * |response m b (u x)|)* (‖x-y‖^((finrank ℝ E:ℝ)+σ))⁻¹))) := by
    rw [rpow_sub hb]
    field_simp
  rw [hh]
  simp only [scaled,hx,ite_false,work,form,Function.comp_apply,kernel,radial,rpow_neg hd.le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by positivity)) hc.le)
    (by positivity)) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

def ratio (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) :=
  σ / (finrank ℝ E:ℝ)

def decay (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m p σ : ℝ) :=
  m - 1 + p * ratio E σ

def rate (μ : Measure E) (m p σ c J : ℝ) :=
  (coeff μ p σ (k m*c)⁻¹ * J^(ratio E σ))⁻¹

omit [BorelSpace E] in
theorem rate_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hm : 0 < m) (hc : 0 < c) (hJ : 0 < J) (p σ : ℝ) :
    0 < rate μ m p σ c J := inv_pos.mpr
      (mul_pos (coeff_pos μ p σ (inv_pos.mpr (mul_pos (k_pos hm) hc))) (rpow_pos_of_pos hJ _))

theorem row [Nontrivial E] (hp : 0 < p) (hσ : 0 < σ) (hc : 0 < c) (hm : 0 < m)
    (hb : 0 < b) (hJ : 0 < J) (hM : powerMass μ p (truncated u b) ≤ J)
    (hP : 0 < powerMass μ p (truncated u b))
    (hi : Integrable (fun y => |truncated u b y|^p) μ)
    (x : E) (hf : Integrable (fun y => work u σ c m b (x,y)) μ) :
    rate μ m p σ c J * b^(1 + decay E m p σ) * |response m b (u x)| ≤
      ∫ y, work u σ c m b (x,y) ∂μ := by
  have hn : 0 ≤ ∫ y, work u σ c m b (x,y) ∂μ := integral_nonneg (fun y => work_nonneg hc u σ m b (x,y))
  by_cases hx : response m b (u x) = 0
  · rw [hx,abs_zero,mul_zero]
    exact hn
  let d := p - p * ratio E σ
  let L := (b^(d-m) / |response m b (u x)|)
  let C := coeff μ p σ (k m*c)⁻¹
  let I := ∫ y, work u σ c m b (x,y) ∂μ
  have hL : 0 < L := div_pos (rpow_pos_of_pos hb _) (abs_pos.mpr hx)
  have hC : 0 < C := coeff_pos μ p σ (inv_pos.mpr (mul_pos (k_pos hm) hc))
  have h₁ := not_le.mp (mt (response_zero hm hb (u x)).mpr hx)
  have ht : |truncated u b x| = b := by
    rw [truncated,min_eq_right h₁.le,abs_of_pos hb]
  have he : (fun y => scaled u σ c m b d (x,y)) =
      (fun y => L * work u σ c m b (x,y)) := by
    funext y
    simp only [scaled,hx,ite_false,L]
  have hi' : Integrable (fun y => scaled u σ c m b d (x,y)) μ := by
    rw [he]
    exact hf.const_mul L
  have hr := (scaled_lower hc hm hb u σ d).pointwise hp hσ
    (inv_pos.mpr (mul_pos (k_pos hm) hc)) (by unfold d ratio; ring) hi hP x hi'
  rw [ht,he,integral_const_mul] at hr
  have hratio : 0 ≤ ratio E σ := by unfold ratio; positivity
  have h₂ : b^p ≤ C * J^(ratio E σ) * (L*I) :=
    hr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hP.le hM hratio) hC.le)
      (mul_nonneg hL.le hn))
  have h₃ : 0 < C * J^(ratio E σ) := by positivity
  have h₄ : b^p = b^(1+decay E m p σ) * |response m b (u x)| * L := by
    have hpos := abs_pos.mpr hx
    unfold L
    rw [mul_assoc,mul_div_cancel₀ _ hpos.ne',← rpow_add hb]
    congr 1
    unfold decay d
    ring
  rw [h₄] at h₂
  change (C * J^(ratio E σ))⁻¹ * _ * _ ≤ I
  rw [mul_assoc,inv_mul_le_iff₀ h₃]
  exact le_of_mul_le_mul_right (by linarith only [h₂]) hL

#print axioms row

end NonLocalLib.Application.E6StepRows

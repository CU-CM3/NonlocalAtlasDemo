module

public import NonLocalLib.Application.H9ContinueVolterraLine
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Control of both horizontal ends
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

theorem Decay.exp_diff (h : Decay F θ p C) (t : ℝ) :
    DifferentiableOn ℂ (exponential t F) (sectorPoints θ) := by
  refine DifferentiableOn.smul ?_ h.diff
  fun_prop

theorem Decay.horizontal (h : Decay F θ p C) (t δ b D A : ℝ) (X : ℝ → ℝ)
    (hb : b ≠ 0)
    (hx : ∀ᶠ R : ℝ in atTop, |X R-δ| ≤ D*R ∧
      ∀ x ∈ uIcc δ (X R), line x (R*b) ∈ sectorPoints θ ∧ t*x ≤ A) :
    Tendsto (fun R => crossbar δ (X R) (R*b) (exponential t F)) atTop (𝓝 0) := by
  let L := Real.exp A * C * |b|^(-p) * D
  have hp := h.order
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (g := fun R : ℝ => L * R^(-(p-1))) ?_
    (by simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul L)
  filter_upwards [hx,eventually_gt_atTop (0:ℝ)] with R hR hr
  have hB : 0 < |R*b| := abs_pos.mpr (mul_ne_zero hr.ne' hb)
  have he : ∀ x ∈ uIoc δ (X R),
      ‖exponential t F (line x (R*b))‖ ≤ Real.exp A * (C * |R*b|^(-p)) := by
    intro x hs
    obtain ⟨hz,hx⟩ := hR.2 x (uIoc_subset_uIcc hs)
    rw [exp_norm,show (line x (R*b)).re = x by simp [line]]
    have hle := (le_max_right _ _).trans (line_max x (R*b))
    exact mul_le_mul (Real.exp_le_exp.mpr hx)
      ((h.bound _ hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hB hle (by linarith)) h.pos.le))
      (norm_nonneg _) (Real.exp_pos _).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans ?_
  have hc := h.pos
  refine (mul_le_mul_of_nonneg_left hR.1 (by positivity :
    0 ≤ Real.exp A * (C * |R*b|^(-p)))).trans_eq ?_
  rw [abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg _),
    show -(p-1) = -p+1 by ring,Real.rpow_add hr,Real.rpow_one]
  unfold L
  ring

theorem Decay.fixed_horizontal (h : Decay F θ p C) (t : ℝ) (hd : 0 < δ)
    (ha : 0 < a) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun R => crossbar δ a (R*b) (exponential t F)) atTop (𝓝 0) := by
  apply h.horizontal t δ b |a-δ| (|t| * max δ a) (fun _ => a) hb
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  refine ⟨le_mul_of_one_le_right (abs_nonneg _) hR,fun x hx => ?_⟩
  have hp := (lt_min hd ha).trans_le hx.1
  refine ⟨right_sector h.angle (by simpa [line] using hp),?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self t) hp.le).trans
    (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))

theorem long_sector (hd : 0 < δ) (ha : Real.pi / 2 < θ) (hl : θ < Real.pi) :
    ∀ᶠ R : ℝ in atTop, Sector (Real.pi/(R*Real.sin θ)) δ R θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans ha) hl
  filter_upwards [eventually_ge_atTop δ,eventually_ge_atTop (δ/Real.sin θ)] with R hr hr'
  have hp := mul_pos (hd.trans_le hr) hs
  exact ⟨div_pos Real.pi_pos hp,hd,ha,hl,hr,(div_le_iff₀ hs).mp hr',div_mul_cancel₀ _ hp.ne'⟩

theorem Decay.ray_horizontal (h : Decay F θ p C) (ht : 0 ≤ t) (hd : 0 < δ)
    (hs : s = 1 ∨ s = -1) :
    Tendsto (fun R => crossbar δ (R*Real.cos (s*θ)) (R*Real.sin (s*θ)) (exponential t F))
      atTop (𝓝 0) := by
  have hs' := Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans h.angle) h.limit
  have hn : Real.sin (s*θ) ≠ 0 := by
    rcases hs with rfl|rfl <;> simp [hs'.ne']
  apply h.horizontal t δ (Real.sin (s*θ)) 2 (t*δ) (fun R => R*Real.cos (s*θ)) hn
  filter_upwards [long_sector hd h.angle h.limit] with R g
  have hr := hd.trans_le g.ray
  have he : Real.cos (s*θ) = Real.cos θ := by rcases hs with rfl|rfl <;> simp
  have hneg : R*Real.cos (s*θ) ≤ δ := by
    rw [he]
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le g.cos_nonpositive).trans hd.le
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hneg)]
    have hy := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (s*θ)) hr.le
    linarith only [g.ray,hy]
  intro x hx
  have hx' := hx
  rw [uIcc_of_ge hneg] at hx'
  refine ⟨g.patch_sector hs ?_,mul_le_mul_of_nonneg_left hx'.2 ht⟩
  exact subset_convexHull ℝ _ (.inr (.inr ⟨x,hx,rfl⟩))

#print axioms Decay.ray_horizontal

end NonLocalLib.Application.H9Continue

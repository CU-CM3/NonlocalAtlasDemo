module

public import NonLocalLib.Application.H9ContinueVolterraCone
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# H9 · Absolute convergence on vertical inversion lines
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

open scoped Pointwise

def profile (p δ y : ℝ) := (max δ |y|)^(-p)

theorem profile_integrable (hp : 1 < p) (hδ : 0 < δ) : Integrable (profile p δ) := by
  have hi : IntegrableOn (profile p δ) (Ioi δ) := by
    apply (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) hδ).congr_fun _ measurableSet_Ioi
    intro y hy
    rw [profile,abs_of_pos (hδ.trans hy),max_eq_right (le_of_lt hy)]
  have hc : IntegrableOn (profile p δ) (Icc (-δ) δ) := by
    apply (integrableOn_const (C := δ^(-p)) (by finiteness :
      volume (Icc (-δ) δ) ≠ ⊤)).congr_fun _ measurableSet_Icc
    intro y hy
    rw [profile,max_eq_left (abs_le.mpr hy)]
  have hn : IntegrableOn (profile p δ) (Iio (-δ)) := by
    have he : -(Ioi δ) = Iio (-δ) := by
      ext y
      change δ < -y ↔ y < -δ
      constructor <;> intro h <;> linarith
    rw [← he]
    unfold profile
    simpa only [profile,abs_neg] using hi.comp_neg
  rw [← integrableOn_univ]
  apply ((hn.union hc).union hi).mono_set
  intro y _
  change (y < -δ ∨ -δ ≤ y ∧ y ≤ δ) ∨ δ < y
  exact (le_or_gt y δ).imp_left fun h => (lt_or_ge y (-δ)).imp_right fun hh => ⟨hh,h⟩

theorem line_max (x y : ℝ) : max x |y| ≤ ‖line x y‖ := by
  have he : (line x y).re = x := by simp [line]
  have hi : (line x y).im = y := by simp [line]
  exact max_le ((le_abs_self _).trans (by simpa only [he] using abs_re_le_norm (line x y)))
    (by simpa only [hi] using abs_im_le_norm (line x y))

def exponential (t : ℝ) (F : ℂ → E) (z : ℂ) := exp ((t:ℂ)*z) • F z

def bromwich (δ t : ℝ) (F : ℂ → E) :=
  normalization • ∫ y : ℝ, I • exponential t F (line δ y)

theorem exp_norm (F : ℂ → E) (t : ℝ) (z : ℂ) :
    ‖exponential t F z‖ = Real.exp (t*z.re) * ‖F z‖ := by
  simp [exponential,norm_smul,Complex.norm_exp]

theorem Decay.line_cont (h : Decay F θ p C) (hδ : 0 < δ) :
    Continuous (fun y => F (line δ y)) :=
  h.diff.continuousOn.comp_continuous (by unfold line; fun_prop)
    (fun y => right_sector h.angle (by simpa [line] using hδ))

theorem Decay.exp_line_cont (h : Decay F θ p C) (hδ : 0 < δ) (t : ℝ) :
    Continuous (fun y => exponential t F (line δ y)) := by
  unfold exponential
  refine Continuous.smul ?_ (h.line_cont hδ)
  unfold line
  fun_prop

theorem Decay.line_profile (h : Decay F θ p C) (hδ : 0 < δ) (y : ℝ) :
    ‖F (line δ y)‖ ≤ C * profile p δ y :=
  (h.right (by simpa [line] using hδ : 0 < (line δ y).re)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hδ.trans_le (le_max_left _ _)) (line_max _ _) (neg_nonpos.mpr (by linarith [h.order]))) h.pos.le)

theorem Decay.line_integrable (h : Decay F θ p C) (hδ : 0 < δ) :
    Integrable (fun y => F (line δ y)) :=
  ((profile_integrable h.order hδ).const_mul C).mono' (h.line_cont hδ).aestronglyMeasurable
    (Eventually.of_forall (h.line_profile hδ))

theorem Decay.exponential_integrable (h : Decay F θ p C) (hδ : 0 < δ) (t : ℝ) :
    Integrable (fun y => exponential t F (line δ y)) := by
  refine ((h.line_integrable hδ).norm.const_mul (Real.exp (t*δ))).mono'
    (h.exp_line_cont hδ _).aestronglyMeasurable (Eventually.of_forall (fun y => ?_))
  rw [exp_norm]
  simp [line]

theorem Decay.vertical_integrable (h : Decay F θ p C) (hδ : 0 < δ) (t : ℝ) :
    Integrable (fun y => I • exponential t F (line δ y)) :=
  (h.exponential_integrable hδ t).smul _

#print axioms Decay.vertical_integrable

end NonLocalLib.Application.H9Continue

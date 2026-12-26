module

public import NonLocalLib.Application.H9ContinueVolterraHorizontal
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Vertical-line independence and causality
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

def finiteVertical (δ R : ℝ) (F : ℂ → E) :=
  ∫ y in (-R)..R, I • F (line δ y)

theorem Decay.vertical_limit (h : Decay F θ p C) (hd : 0 < δ) (t : ℝ) :
    Tendsto (fun R => finiteVertical δ R (exponential t F)) atTop
      (𝓝 (∫ y : ℝ, I • exponential t F (line δ y))) :=
  intervalIntegral_tendsto_integral (h.vertical_integrable hd t)
     tendsto_neg_atTop_atBot tendsto_id

theorem Decay.rectangle (h : Decay F θ p C) (t R : ℝ) (hd : 0 < δ) (ha : 0 < a) :
    crossbar δ a (R * (-1)) (exponential t F) -
      crossbar δ a (R * 1) (exponential t F) +
      finiteVertical a R (exponential t F) -
      finiteVertical δ R (exponential t F) = 0 := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn
    (exponential t F) (line δ (-R)) (line a R)
  have hr (x y : ℝ) : (line x y).re = x := by simp [line]
  have hi (x y : ℝ) : (line x y).im = y := by simp [line]
  simp only [hr,hi] at hc
  simp only [crossbar,finiteVertical,mul_neg_one,mul_one,intervalIntegral.integral_smul]
  apply hc
  apply (h.exp_diff t).mono
  intro z hz
  exact right_sector h.angle ((lt_min hd ha).trans_le hz.1.1)

theorem Decay.translate (h : Decay F θ p C) (hd : 0 < δ) (ha : 0 < a) (t : ℝ) :
    bromwich a t F = bromwich δ t F := by
  have hn := h.fixed_horizontal t hd ha (b := -1) (by norm_num)
  have hp := h.fixed_horizontal t hd ha (b := 1) one_ne_zero
  have he := (((hn.sub hp).add (h.vertical_limit ha t)).sub (h.vertical_limit hd t))
  have hc := he.congr (fun R => h.rectangle t R hd ha)
  have hz := tendsto_nhds_unique hc tendsto_const_nhds
  rw [sub_zero,zero_add,sub_eq_zero] at hz
  rw [bromwich,bromwich,hz]

theorem Decay.causal (h : Decay F θ p C) (hd : 0 < δ) (ht : t ≤ 0) : bromwich δ t F = 0 := by
  have hp : 0 < p := zero_lt_one.trans h.order
  have hbound (a : ℝ) (ha : 0 < a) (y : ℝ) :
      ‖I • exponential t F (line a y)‖ ≤ C * (max a |y|)^(-p) := by
    rw [norm_smul,norm_I,one_mul,exp_norm,show (line a y).re = a by simp [line]]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg ht ha.le))).trans (h.line_profile ha y)
  have hi : Tendsto (fun a => ∫ y : ℝ, I • exponential t F (line a y)) atTop (𝓝 0) := by
    have he := tendsto_integral_filter_of_dominated_convergence
      (F := fun a y => I • exponential t F (line a y)) (f := fun _ => (0:E))
      (l := atTop) (fun y => C * profile p 1 y) ?_ ?_
      ((profile_integrable h.order zero_lt_one).const_mul C) ?_
    · simpa using he
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
      exact (h.vertical_integrable ha t).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
      filter_upwards with y
      exact (hbound a (zero_lt_one.trans_le ha) y).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max_right _ ha) (neg_nonpos.mpr hp.le))
          h.pos.le)
    · filter_upwards with y
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (g := fun a => C * a^(-p)) ?_ (by simpa using (tendsto_rpow_neg_atTop hp).const_mul C)
      filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop |y|] with a ha hy
      simpa only [max_eq_left hy] using hbound a ha y
  have hb : Tendsto (fun a => bromwich a t F) atTop (𝓝 0) := by
    simpa only [bromwich,smul_zero] using hi.const_smul normalization
  apply tendsto_nhds_unique _ hb
  exact (tendsto_const_nhds (x := bromwich δ t F)).congr'
    ((eventually_gt_atTop (0:ℝ)).mono (fun a ha => (h.translate hd ha t).symm))

theorem Decay.bromwich_cont (h : Decay F θ p C) (hd : 0 < δ) :
    Continuous (fun t => bromwich δ t F) := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold ContinuousAt bromwich
  apply Tendsto.const_smul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => Real.exp ((t+1)*δ) * ‖F (line δ y)‖)
    (Eventually.of_forall (fun a => (h.vertical_integrable hd a).aestronglyMeasurable))
    ?_ ((h.line_integrable hd).norm.const_mul _) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one t)] with a ha
    filter_upwards with y
    rw [norm_smul,norm_I,one_mul,exp_norm,show (line δ y).re = δ by simp [line]]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha.le hd.le)) (norm_nonneg _)
  · filter_upwards with y
    exact (show Continuous (fun a => I • exponential a F (line δ y)) from by
      unfold exponential
      fun_prop).continuousAt

#print axioms Decay.translate
#print axioms Decay.causal

end NonLocalLib.Application.H9Continue

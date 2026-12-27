module

public import NonLocalLib.Application.E4BoundRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Local cost of a Lipschitz multiplier
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem residual_le (hp : 0 < p) (ht : k ≤ t) (hg : 0 < g) (hL : 0 ≤ L)
    (hc : ∀ x y, |φ x-φ y| ≤ L * min (‖x-y‖/g) 1)
    (a : ℝ) (u : E → ℝ) (z : E × E) :
    residual p a (above u t) φ z ≤ L^p * bothRows (scaled p a g) (trunc p k u) z := by
  rcases z with ⟨x,y⟩
  have hℓ : 0 ≤ min (‖x-y‖/g) 1 := le_min (by positivity) zero_le_one
  have h₁ := rpow_le_rpow (abs_nonneg _) (hc x y) hp.le
  rw [mul_rpow hL hℓ] at h₁
  have h₂ := add_le_add (trunc_mono hp ht u x) (trunc_mono hp ht u y)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (rad_nn a (x-y))) h₁
    (by positivity) (mul_nonneg (rad_nn _ _)
      (add_nonneg (trunc_pos _ _ _ _) (trunc_pos _ _ _ _)))
  refine hh.trans_eq ?_
  simp only [bothRows,row,scaled,radial,Pi.add_apply,Function.comp_apply,
    Prod.fst_swap,Prod.snd_swap]
  rw [norm_sub_rev y x]
  ring

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem trunc_finite {ν : Measure E} (hp : 0 < p) (hk : 0 ≤ k)
    (hu : Space ν p a u) : Integrable (trunc p k u) ν := by
  have he : trunc p k u = pth p (excess k u) := by
    ext1 x
    rw [pth,abs_of_nonneg (exc_nn _ _ _)]
    rfl
  rw [he]
  exact exc_int hp hu.measurable hu.finite hk

def price (μ : Measure E) (p σ : ℝ) := ∫ x, gain p (dim E + σ) x ∂μ

theorem cutoff_error (hp : 0 < p) (hk : 0 ≤ k) (ht : k ≤ t) (hg : 0 < g) (hL : 0 ≤ L)
    (hc : ∀ x y, |φ x-φ y| ≤ L * min (‖x-y‖/g) 1) (hm : Measurable φ)
    (hu : Space (μ.restrict B) p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    let ν := μ.restrict B
    let J := residual p (dim E+σ) (above u t) φ
    Integrable J (ν.prod ν) ∧
      (∫ z, J z ∂ν.prod ν) ≤ L^p * (2 * (g^(-σ) * price μ p σ) * moment μ B p k u) := by
  have hμ := hu.measurable
  obtain ⟨hi,he⟩ := scale_gain hg hgain
  have hm' : Measurable (trunc p k u) := by unfold trunc clip; fun_prop
  have hj : Measurable (scaled p (dim E+σ) g : E → ℝ) := by unfold scaled radial; fun_prop
  obtain ⟨h₁,h₂⟩ := local_pair hj hi (scaled_nonneg _ _ hg) hm' (trunc_finite hp hk hu)
    (trunc_pos _ _ _)
  let J := residual p (dim E+σ) (above u t) φ
  have hJ : Measurable J := by unfold J E12Energy.residual radial above clip; fun_prop
  have h₃ := residual_le hp ht hg hL hc (dim E+σ) u
  have hi' := (h₁.const_mul (L^p)).mono_nonneg hJ.aestronglyMeasurable
    (Eventually.of_forall (res_nn p _ _ _)) (Eventually.of_forall h₃)
  refine ⟨hi',(integral_mono hi' (h₁.const_mul _) h₃).trans ?_⟩
  rw [integral_const_mul]
  rw [he] at h₂
  exact mul_le_mul_of_nonneg_left h₂ (rpow_nonneg hL _)

end NonLocalLib.Application.E4.Bound

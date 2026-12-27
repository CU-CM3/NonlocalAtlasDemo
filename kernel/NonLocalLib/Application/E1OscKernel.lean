module

public import NonLocalLib.Application.E1OscIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Exterior mass of the radial kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

def shell (a : ℝ) (o y : E) := radial a (o-y)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_eq (hg : 0 < g) (hx : g ≤ ‖x-y‖) (p a : ℝ) :
    scaled p a g (x-y) = shell a x y := by
  rw [scaled,min_eq_right ((one_le_div hg).mpr hx),Real.one_rpow,mul_one,shell]

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem dist_out (hy : y ∉ ball o r) : r ≤ ‖o-y‖ := by
  simpa only [mem_ball,not_lt,dist_comm y o,dist_eq_norm] using hy

theorem shell_estimate (hR : 0 < R) (hgain : Integrable (gain p (dim E+σ)) μ) (o : E) :
    Integrable (shell (dim E+σ) o) (μ.restrict (ball o R)ᶜ) ∧
    (∫ y in (ball o R)ᶜ, shell (dim E+σ) o y ∂μ) ≤ R^(-σ) * price μ p σ := by
  obtain ⟨hi,he⟩ := scale_gain hR hgain
  let J := scaled p (dim E+σ) R (E := E)
  have h : (fun y => J (o-y)) =ᵐ[μ.restrict (ball o R)ᶜ] shell (dim E+σ) o := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    exact shell_eq hR (dist_out hy) p _
  have hj := hi.comp_sub_left o
  refine ⟨hj.restrict.congr h,?_⟩
  rw [← integral_congr_ae h]
  refine (setIntegral_le_integral hj (Eventually.of_forall fun x =>
    scaled_nonneg p _ hR (o-x))).trans_eq ?_
  simpa only [J,integral_sub_left_eq_self,price] using he

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem price_nn' (μ : Measure E) (p σ : ℝ) : 0 ≤ price μ p σ :=
  integral_nonneg (gain_pos _ _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem shift_space {ν : Measure E} [IsFiniteMeasure ν] (hu : Space ν p a u)
    (hp : 0 < p) (k : ℝ) : Space ν p a (fun x => u x-k) := by
  have hm := hu.measurable
  refine ⟨hm.sub measurable_const,?_,?_⟩
  · refine ((hu.finite.add (integrable_const (|k|^p))).const_mul ((2:ℝ)^p)).mono_nonneg
      (show Measurable (fun x => |u x-k|^p) by fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun x => by positivity) (Eventually.of_forall fun x => ?_)
    exact (rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp.le).trans
      (sum_power hp.le (abs_nonneg _) (abs_nonneg _))
  exact hu.seminorm.congr (Eventually.of_forall fun z => by
    simp only [density,sub_sub_sub_cancel_right])

end NonLocalLib.Application.E1.Osc

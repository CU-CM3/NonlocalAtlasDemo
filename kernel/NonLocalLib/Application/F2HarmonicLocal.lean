module

public import NonLocalLib.Application.E2HarnackTheorem
public import NonLocalLib.Application.E3Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Local energy of a smooth function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
theorem smooth_energy (hu : ContDiff ℝ ∞ u) (o : E) (r : ℝ)
    (hg : Integrable (gain 2 a) μ) :
    Space (μ.restrict (ball o r)) 2 a u := by
  have hm : Measurable u := hu.continuous.measurable
  have hc : Continuous (fun x => |u x| ^ (2:ℝ)) := by
    simp only [rpow_two]
    have := hu.continuous
    fun_prop
  refine ⟨hm,(hc.continuousOn.integrableOn_compact (isCompact_closedBall o r)).mono_set ball_subset_closedBall,?_⟩
  obtain ⟨R,hR'⟩ := exists_gt (max r (0:ℝ))
  obtain ⟨hR,hsub⟩ := max_lt_iff.mp hR'
  let b : ContDiffBump o := ⟨R,2*R,hsub,by linarith⟩
  have hf : ContDiff ℝ 1 (fun x => b x*u x) :=
    ((show ContDiff ℝ ∞ b from b.contDiff).mul hu).of_le (by simp)
  have hk : HasCompactSupport (fun x => b x*u x) := b.hasCompactSupport.mul_right (f' := u)
  obtain ⟨M,h⟩ := E3Signed.cutoff hf hk (subset_univ _)
  have he (x : E) (hx : x ∈ ball o r) : b x*u x = u x := by
    rw [b.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball hR.le hx)),one_mul]
  let B := ball o r
  have hB : MeasurableSet B := measurableSet_ball
  have hi : Integrable (B.indicator (fun _ => M^(2:ℝ))) μ :=
    (integrable_indicator_iff hB).mpr (integrableOn_const (measure_ball_lt_top.ne))
  have hj := pair_int (measurable_const.indicator hB) hi hg
  rw [Measure.prod_restrict]
  refine hj.restrict.mono_nonneg (show Measurable (density 2 a u) by
    unfold density radial;fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun z => mul_nonneg (rad_nn _ _) (by positivity)) ?_
  filter_upwards [ae_restrict_mem (hB.prod hB)] with z hz
  have hl := h.osc z.1 z.2
  rw [he _ hz.1,he _ hz.2] at hl
  rw [indicator_of_mem (show z.1 ∈ B from hz.1),indicator_of_mem (show z.2 ∈ B from hz.2)]
  unfold density gain
  have hn : 0 ≤ min ‖z.1-z.2‖ 1 := le_min (norm_nonneg _) zero_le_one
  have hv := rpow_le_rpow (abs_nonneg _) hl (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_rpow h.constant hn] at hv
  refine (mul_le_mul_of_nonneg_left hv (rad_nn _ _)).trans ?_
  rw [mul_comm (M^(2:ℝ)) _,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (rpow_nonneg h.constant _)) (gain_pos _ _ _)

end NonLocalLib.Application.F2.Harmonic

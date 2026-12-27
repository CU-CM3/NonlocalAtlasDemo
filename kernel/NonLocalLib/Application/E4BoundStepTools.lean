module

public import NonLocalLib.Application.E4BoundFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Keeping the forcing estimate and measuring the new superlevel set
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

open TestSplit

variable {ρ τ : ℝ}

theorem Source.shrink {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    {S T : Set X} (hf : Source (ν.restrict S) b F f) (hi : T ⊆ S) (hm : MeasurableSet T) :
    Source (ν.restrict T) b F f := by
  have he : (ν.restrict S).restrict T = ν.restrict T := by
    rw [Measure.restrict_restrict hm,inter_eq_left.mpr hi]
  refine ⟨hf.nonneg,hf.finite.mono_measure (Measure.restrict_mono hi le_rfl),fun B => ?_⟩
  rw [← he, Measure.restrict_restrict' hm, Measure.real,Measure.restrict_apply' hm]
  exact hf.estimate _

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem from_target [IsFiniteMeasure (μ.restrict B)] (hp : 0 < p) (hk : 0 ≤ k)
    (ht : t-k = H/d) (hH : 0 < H) (hd : 0 < d)
    (hu : Space (μ.restrict B) p a u)
    (hv : Measurable (product (above u t) φ))
    (h : moment μ B p k u ≤ target μ p R H Z d) :
    count (μ.restrict B) (product (above u t) φ) 0 ≤ capacity μ (width R d Z) := by
  have he := div_pos hH hd
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos he p)).mp
  refine le_trans (count_le hv (trunc_finite hp hk hu) (trunc_pos p k u) ?_) h
  intro x hx
  have hx' : t < u x := by
    apply exc_lt (v := u) (x := x)
    intro hh
    change 0 < excess t u x * φ x at hx
    simp [hh] at hx
  exact rpow_le_rpow he.le ((show H/d ≤ u x-k by linarith).trans (le_max_left _ _)) hp.le

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem inner_moment (hc : Ramp o r g φ) (hg : 0 < g)
    (hi : Integrable (pth p (product (above u t) φ)) (μ.restrict (ball o r))) :
    moment μ (ball o (r-2*g)) p t u ≤
      ∫ x in ball o r, pth p (product (above u t) φ) x ∂μ := by
  have hin : ball o (r-2*g) ⊆ ball o r := ball_subset_ball (by linarith)
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball ?_))
    (setIntegral_mono_set hi (Eventually.of_forall (pth_nn _ _)) (Eventually.of_forall hin))
  intro x hx
  rw [pth,product,hc.inner _ hx,mul_one,abs_of_nonneg (nonneg _)]
  rfl

end NonLocalLib.Application.E4.Bound

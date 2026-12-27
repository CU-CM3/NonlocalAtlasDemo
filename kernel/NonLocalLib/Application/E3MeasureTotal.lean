module

public import NonLocalLib.Application.E3MeasureMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Integrating the full dissipation bound over the comparison ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

theorem total (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hA : 0 < A) (hM : 0 < M)
    (hm : 0 < margin (dim E) p σ)
    (hK : Frame μ (dim E+σ) L K₀) (hg : Gap p (64*M) k) (hk : 0 < k)
    (hu : Space μ p (dim E+σ) u) (hv : Replacement μ p (dim E+σ) K₀ (ball o (R/2)) u v)
    (hs : Limited μ (ball o R) K₀ p u F)
    (hw : Moment μ (expo p) (u-v) o R A)
    (hc : Moment μ (expo p) (delta u c) o R (M*A))
    (he : A = average μ (expo p) (u-v) o R) :
    let V := μ.real (ball o R)
    V*A^(expo p) ≤ V*(A/4)^(expo p) + V*(M*A)^(expo p)/(64*M)^(expo p) +
      F/rate μ p σ k R A := by
  obtain ⟨hh,h₀⟩ := hw.first hA (expo_one p)
  obtain ⟨hh',h₁⟩ := hc.first (mul_pos hM hA) (expo_one p)
  have h₂ : Sample μ o R A M (u-v) (delta u c) := by
    refine ⟨?_,hh,hh',h₀,h₁⟩
    filter_upwards [hv.equal] with y hy
    intro hn;rw [Pi.sub_apply,hy hn,sub_self]
  let B := ball o R
  let G := loss K₀ p (A/8) (margin (dim E) p σ) u v
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hj,hj'⟩ := dissipation hp hR (show 0 < A/8 by positivity) hm hK hu hv hs
  have hi : Integrable (fun x => ∫ y, G (x,y) ∂μ) μ := hj.integral_prod_left
  have ht : (∫ x in B, ∫ y, G (x,y) ∂μ ∂μ) ≤ F := by
    refine (setIntegral_le_integral hi
      (Eventually.of_forall fun x => integral_nonneg
        (fun y => loss_nn hp (by positivity) hm hK u v (x,y)))).trans ?_
    rw [← integral_prod G hj]
    exact hj'
  let D := (64*M)^(expo p)
  let Z := rate μ p σ k R A
  have h₃ : Integrable (fun x => (A/4)^(expo p)+|delta u c x|^(expo p)/D)
      (μ.restrict B) := (integrable_const _).add (hc.finite.div_const _)
  have ht' : (∫ x in B, |(u-v) x|^(expo p) ∂μ) ≤
      ∫ x in B, (A/4)^(expo p)+|delta u c x|^(expo p)/D+(∫ y, G (x,y) ∂μ)/Z ∂μ := by
    refine integral_mono_ae hw.finite (h₃.add (hi.restrict.div_const _)) ?_
    filter_upwards [ae_restrict_of_ae h₂.off,ae_restrict_of_ae hj.prod_right_ae] with x hx hx'
    exact h₂.row hp ha hR hA hM hm hK hg hk hx hx'
  unfold B at ht' h₃
  rw [raw_mean μ _ o hR (expo_pos p),← he,integral_add h₃ (hi.restrict.div_const _),
    integral_add (integrable_const _) (hc.finite.div_const D),
    setIntegral_const,smul_eq_mul,integral_div,integral_div] at ht'
  exact ht'.trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right hc.bound (by unfold D;positivity)))
    (div_le_div_of_nonneg_right ht (rate_pos μ hk hm hR hA).le))

end NonLocalLib.Application.E3.MeasureData

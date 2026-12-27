module

public import NonLocalLib.Application.E3MeasureWide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Lower bound on the dissipation seen by a single point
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem partners (hp : 1 < p) (ha : 0 ≤ a) (hA : 0 < A) (hβ : 0 < β)
    (hK : Frame μ a L K₀) (hg : Gap p (64*M) k) (hk : 0 < k)
    (he : t = |(u-v) x|) (ht : A/4 ≤ t) (hx : |delta u c x| ≤ 64*M*t) (r : ℝ) :
    Partners x r t M ((4*r)^(-a)*signal p (A/8) β k t) (u-v) (delta u c)
      (fun y => loss K₀ p (A/8) β u v (x,y)) := by
  intro y hd hw hy
  have ht' : 0 < t := by linarith
  have hxy : x ≠ y := by
    rintro rfl
    linarith only [ht',he,hw]
  have hr := dist_pos.mpr hxy
  have h₁ : (4*r)^(-a) ≤ K₀ x y := by
    refine le_trans ?_ (hK.lower x y)
    rw [radial,← dist_eq_norm]
    exact rpow_le_rpow_of_nonpos hr hd (neg_nonpos.mpr ha)
  have h₂ : |u x-u y| ≤ 2*(64*M)*t := by
    unfold delta at hx hy
    have h₀ := abs_sub_le (u x) c (u y)
    rw [abs_sub_comm c] at h₀
    linarith only [h₀,hx,hy]
  refine mul_le_mul h₁ ?_ (signal_nn _ (by positivity) hβ hk ht') (hK.upper.pos _ _)
  rw [he] at h₂ hw ht ⊢
  exact hg.both hp hk (by positivity) hβ (by simp only [Pi.sub_apply];ring) (by linarith) hw h₂

theorem Sample.bound (h : Sample μ o R A M (u-v) (delta u c))
    (hp : 1 < p) (ha : 0 ≤ a) (hR : 0 < R) (hA : 0 < A) (hM : 0 < M) (hβ : 0 < β)
    (hK : Frame μ a L K₀) (hg : Gap p (64*M) k) (hk : 0 < k)
    (hi : x ∈ ball o (R/2)) (he : t = |(u-v) x|) (ht : A/4 ≤ t) (hx : |delta u c x| ≤ 64*M*t)
    (hj : Integrable (fun y => loss K₀ p (A/8) β u v (x,y)) μ) :
    let r := radiusAt (dim E) R A t
    unitVol μ*r^(dim E)/128*((4*r)^(-a)*signal p (A/8) β k t)/4 ≤
      ∫ y, loss K₀ p (A/8) β u v (x,y) ∂μ := by
  have ht' : 0 < t := by linarith
  have hr := radius_pos (dim E) hR hA ht'
  exact h.rows hi hR hA hM ht hj (fun y => loss_nn hp (by positivity) hβ hK u v (x,y))
    (mul_nonneg (rpow_nonneg (mul_pos (by norm_num) hr).le _)
      (signal_nn p (by positivity) hβ hk ht')) (partners hp ha hA hβ hK hg hk he ht hx _)

end NonLocalLib.Application.E3.MeasureData

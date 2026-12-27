module

public import NonLocalLib.Application.E4ForceCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · An envelope stable under passage from one ball to the next
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open Gain

def Envelope (μ : Measure E) (w : E → ℝ) (x : E) (c H δ ρ : ℝ) :=
  ∀ᵐ y ∂μ, |w y-c| ≤ H * (max ρ (dist y x))^δ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Envelope.inner (h : Envelope μ w x c H δ ρ) (hH : 0 < H)
    (hd : 0 < δ) (he : ρ ≤ r) :
    ∀ᵐ y ∂μ.restrict (ball x r), |w y-c| ≤ H*r^δ := by
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_ball] with y hy hy'
  exact hy.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (dist_nonneg.trans (le_max_right _ _))
      (max_le he (mem_ball.mp hy').le) hd.le) hH.le)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem far_growth (hp : 1 < p) (hr : 0 < r) (hH : 0 < H)
    (hy : y ∉ ball x r) (hv : |v y| ≤ H*dist y x^δ) (σ : ℝ) :
    far p (dim E+σ) v x y ≤
      H^(p-1)*shell (dim E+(σ-δ*(p-1))) x y := by
  have hn := hr.trans_le (dist_out hy)
  rw [dist_comm,dist_eq_norm] at hv
  unfold far shell radial
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr hp.le)) (by positivity)).trans_eq ?_
  rw [mul_rpow hH.le (by positivity),← rpow_mul hn.le,mul_left_comm,← rpow_add hn]
  congr 2
  ring

theorem Envelope.tail (h : Envelope μ w x c H δ ρ)
    (hrep : Replacement μ p (dim E+σ) (ball x r) w v)
    (hp : 1 < p) (hr : 0 < r) (hH : 0 < H) (he : ρ ≤ r)
    (hv : Remote μ p (dim E+σ) (fun y => v y-c))
    (hg : Integrable (gain p (dim E+(σ-δ*(p-1)))) μ) :
    r^σ * outside μ p σ (fun y => v y-c) x r ≤
      price μ p (σ-δ*(p-1)) * (H*r^δ)^(p-1) := by
  obtain ⟨hi,ht⟩ := shell_estimate hr hg x
  have h₀ : outside μ p σ (fun y => v y-c) x r ≤
      ∫ y in (ball x r)ᶜ, H^(p-1)*shell (dim E+(σ-δ*(p-1))) x y ∂μ := by
    apply integral_mono_ae (hv x r hr) (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,ae_restrict_of_ae h,
      ae_restrict_of_ae hrep.agree] with y hy hw heq
    have hd := le_of_not_gt (mt mem_ball.mpr hy)
    rw [max_eq_right (he.trans hd)] at hw
    exact far_growth (v:=fun y => v y-c) (δ:=δ) hp hr hH hy (by simpa only [heq hy] using hw) σ
  rw [integral_const_mul] at h₀
  refine (mul_le_mul_of_nonneg_left
    (h₀.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)).trans_eq ?_
  rw [mul_rpow hH.le (by positivity),← rpow_mul hr.le,neg_sub, rpow_sub hr]
  field_simp

end NonLocalLib.Application.E4.Force

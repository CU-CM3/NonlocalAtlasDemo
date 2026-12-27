module

public import NonLocalLib.Application.E3MeasureShort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Full-ball sampling when the comparison radius is large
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

theorem Sample.wide (h : Sample μ o R A M w u) (hx : x ∈ ball o (R/2))
    (hR : 0 < R) (hA : 0 < A) (hM : 0 < M) (ht : A/4 ≤ t) (hr : R/2 ≤ r)
    (hj : Integrable J μ) (hn : ∀ y, 0 ≤ J y) (hZ : 0 ≤ Z)
    (hp : Partners x r t M Z w u J) :
    μ.real (ball o R)*Z/4 ≤ ∫ y, J y ∂μ := by
  have ht' : 0 < t := by linarith
  let I := (ball o (R/2)).indicator (fun _ => (1:ℝ))
  have hi : Integrable I μ := (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball
  have hi' (y : E) : 0 ≤ I y := indicator_nonneg (fun _ _ => zero_le_one) y
  have hi₀ : (∫ y in ball o R, I y ∂μ) ≤ μ.real (ball o R)/2 := by
    refine (setIntegral_le_integral hi (Eventually.of_forall hi')).trans ?_
    unfold I
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
    exact half_volume μ o hR
  have h₂ : 2*μ.real (ball o R)*(M*A) ≤ μ.real (ball o R)/4*(64*M*t) := by
    have hh := vol_pos μ o hR
    field_simp
    linarith
  obtain ⟨h₅,h₆⟩ := scaled_row h.second (Subset.refl _) h.mean₂ (by positivity) h₂
  refine fraction measure_ball_lt_top.ne hZ hi.restrict h₅ hi₀ h₆ hi'
    (fun _ => by positivity) hj hn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h.off] with y hy he
  intro hw hu
  have h₀ : y ∉ ball o (R/2) := fun h' => hw.ne (indicator_of_mem h' _)
  rw [mem_ball] at hx hy
  exact hp y (by linarith only [hx,hy,hr,hR,dist_triangle_right x y o])
    (by rw [he h₀,abs_zero];positivity) ((div_lt_one (by positivity)).mp hu).le

theorem Sample.rows (h : Sample μ o R A M w u) (hx : x ∈ ball o (R/2))
    (hR : 0 < R) (hA : 0 < A) (hM : 0 < M) (ht : A/4 ≤ t)
    (hj : Integrable J μ) (hn : ∀ y, 0 ≤ J y) (hZ : 0 ≤ Z)
    (hp : Partners x (radiusAt (dim E) R A t) t M Z w u J) :
    unitVol μ*(radiusAt (dim E) R A t)^(dim E)/128*Z/4 ≤ ∫ y, J y ∂μ := by
  have ht' : 0 < t := by linarith
  rcases le_total (radiusAt (dim E) R A t) (R/2) with hr|hr
  · refine le_trans ?_ (h.short hx hR hA hM ht' rfl hr hj hn hZ hp)
    rw [volume_formula μ x (radius_pos _ hR hA ht')]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (div_le_self (mul_nonneg (unit_pos μ).le
        (rpow_nonneg (radius_pos _ hR hA ht').le _)) (by norm_num)) hZ
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (full_volume μ o hR hA ht) hZ) (by norm_num))
    (h.wide hx hR hA hM ht hr hj hn hZ hp)

end NonLocalLib.Application.E3.MeasureData

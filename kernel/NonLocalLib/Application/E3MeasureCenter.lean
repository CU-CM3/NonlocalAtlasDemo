module

public import NonLocalLib.Application.E3MeasureProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Center local and distant moments using only the profile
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

theorem Profile.finite (hu : Profile μ p σ u) (o : E) (hR : 0 < R) :
    IntegrableOn u (ball o R) μ := by
  have h := Moment.of_average hu.measurable (hu.localQ o R hR) hR (expo_pos p)
    (le_max_right 1 (average μ (expo p) u o R))
  exact (h.first (lt_max_of_lt_left zero_lt_one) (expo_one p)).1

omit [BorelSpace E] [Nontrivial E] in
theorem local_shift (h : Control μ p σ u o R H)
    (hH : 0 < H) (hu : Profile μ p σ u) (hR : 0 < R)
    (hK : 0 < K) (hk : Price μ p σ K) (hc : |c| ≤ 2*H) :
    (∫ x in ball o R, |delta u c x|^(expo p) ∂μ) ≤ μ.real (ball o R)*(K*H)^(expo p) := by
  let _ := finite_ball μ o R
  have hi := hu.localQ o R hR
  have hj := (hi.add (integrable_const ((2*H)^expo p))).const_mul ((2:ℝ)^expo p)
  have h₀ := integral_mono_of_nonneg (Eventually.of_forall (pth_nn (expo p) (delta u c))) hj
    (Eventually.of_forall (fun x => translated_bound (expo_pos p).le hc (u x)))
  simp only [Pi.add_apply] at h₀
  rw [integral_const_mul,integral_add hi (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hH.le] at h₀
  refine h₀.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h.localPart (le_refl _)) (by positivity)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hk.1 (by positivity : 0 ≤ μ.real (ball o R)*H^(expo p))
  rw [mul_rpow hK.le hH.le]
  linarith only [h₁]

theorem Profile.mean (hu : Profile μ p σ u) (h : Orders μ p σ)
    (hR : 0 < R) (hH : 0 < H) (ha : Control μ p σ (delta u c) o R H) :
    |ballMean μ u o R - c| ≤ 2*H := by
  have hv := hu.shift h c
  have hh : Moment μ (expo p) (delta u c) o R H :=
    ⟨hv.measurable,hv.localQ o R hR,ha.localPart⟩
  refine (mean_shift (hu.finite o hR) hR c).trans ?_
  apply (div_le_iff₀ (vol_pos μ o hR)).mpr
  exact (hh.first hH (expo_one p)).2.trans_eq (by ring)

theorem Profile.center (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hR : 0 < R) (hH : 0 < H) (h : Control μ p σ (delta u c) o R H)
    (hK : 0 < K) (hk : Price μ p σ K) :
    globalValue μ p σ u o R ≤ 2*(K*H) := by
  have hv := hu.shift ho c
  have h₀ := hu.mean ho hR hH h
  have hb : Control μ p σ (delta (delta u c) (ballMean μ u o R-c)) o R (K*H) :=
    ⟨local_shift h hH hv hR hK hk h₀,h.tail_shift ho.exp hR hH hv.remote ho.integrable hK hk h₀⟩
  rw [show delta (delta u c) (ballMean μ u o R-c) = delta u (ballMean μ u o R) by
    funext x;simp only [delta,sub_sub_sub_cancel_right]] at hb
  exact hb.to_global ho.exp hR (mul_pos hK hH).le

end NonLocalLib.Application.E3.MeasureData

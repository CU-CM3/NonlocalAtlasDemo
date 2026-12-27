module

public import NonLocalLib.Application.E3ExcessTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Translate the local part of the excess
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

omit [BorelSpace E] [Nontrivial E] in
theorem Control.local_shift (h : Control μ p σ u o R H) (hp : 1 < p)
    (hH : 0 < H) (hu : Space (μ.restrict (ball o R)) p a u)
    (hK : 0 < K) (hk : Price μ p σ K) (hc : |c| ≤ 2*H) :
    (∫ x in ball o R, |delta u c x|^(expo p) ∂μ) ≤ μ.real (ball o R)*(K*H)^(expo p) := by
  let _ := finite_ball μ o R
  have hi := moment_int hu (expo_pos p) (expo_lt hp).le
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

end NonLocalLib.Application.E3.Excess

module

public import NonLocalLib.Application.E4ForceProximity
public import NonLocalLib.Application.E4GainTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The price of interactions across the cutoff radius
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def tariff (p a : ℝ) : ℝ := 2*(2*4)^a * 2^(p-1)

theorem tariff_pos (p a : ℝ) : 0 < tariff p a := by unfold tariff;positivity

def wing (p a U : ℝ) (u : E → ℝ) (o y : E) :=
  U^(p-1)*shell a o y + far p a u o y

theorem wing_pos (p a : ℝ) (hU : 0 ≤ U) (u : E → ℝ) (o y : E) :
    0 ≤ wing p a U u o y :=
  add_nonneg (mul_nonneg (rpow_nonneg hU _) (rad_nn _ _)) (far_nn _ _ _ _ _)

theorem cross_fee (hp : 1 < p) (ha : 0 ≤ a) (hR : 0 < R)
    (hS : S ⊆ ball o (R-R/4)) (hy : y ∉ ball o R)
    (hx : |u x| ≤ U) (hz : ∀ x ∉ S, η x = 0) (hη : ∀ x, |η x| ≤ d) :
    |crossing (kernel a) (gradient p u) η (x,y)| ≤
      tariff p a*d*(S.indicator (fun _ => (1:ℝ)) x * wing p a U u o y) := by
  by_cases hs : x ∈ S
  · have h₀ := hS hs
    have h₁ := ball_subset_ball (show R-R/4 ≤ R by linarith) h₀
    have h₂ := separated (by norm_num : (1:ℝ) ≤ 4) hR le_rfl ha h₁ hy (enclosed h₀)
    have hn := sub_nonneg.mpr hp.le
    have h₃ : |gradient p u x y| ≤ 2^(p-1)*(U^(p-1)+|u y|^(p-1)) := by
      rw [gradient,flux_abs hp]
      exact (E1Admissible.split_bound hn (abs_sub _ _)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_left (rpow_le_rpow (abs_nonneg _) hx hn) _) (by positivity))
    have hk : |kernel a x y + kernel a y x| ≤ 2*((2*4)^a*radial a (o-y)) := by
      have he : kernel a y x = kernel a x y := by simp only [kernel,radial,norm_sub_rev y x]
      rw [he,← two_mul,kernel,abs_of_nonneg (mul_nonneg two_pos.le (rad_nn _ _))]
      exact mul_le_mul_of_nonneg_left h₂ two_pos.le
    simp only [crossing,abs_mul,indicator_of_mem hs]
    refine (mul_le_mul (mul_le_mul hk h₃ (abs_nonneg _) ((abs_nonneg _).trans hk))
      (hη x) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hk) ((abs_nonneg _).trans h₃))).trans_eq ?_
    unfold tariff wing shell far; ring
  simp only [crossing,hz x hs,indicator_of_notMem hs,mul_zero,zero_mul,abs_zero,le_refl]

end NonLocalLib.Application.E4.Force

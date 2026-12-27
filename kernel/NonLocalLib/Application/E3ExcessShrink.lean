module

public import NonLocalLib.Application.E3ExcessRatio
public import NonLocalLib.Application.E3ExcessAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Moment comparison on concentric subballs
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

theorem Control.shrink (hh : Control μ p σ u o R H) (hp : 1 < p) (hs : 0 < σ)
    (hr : 0 < r) (hr' : r ≤ R) (hD : 0 < D) (h : R ≤ D*r)
    (hH : 0 < H) (hu : Space (μ.restrict (ball o R)) p (dim E+σ) u)
    (ht : Remote μ p (dim E+σ) u) (hK : 0 < K) (hk : Loss μ p D K) :
    Control μ p σ u o r (K*H) := by
  have hR := hr.trans_le hr'
  constructor
  · have hi := moment_int hu (expo_pos p) (expo_lt hp).le
    have h₀ := (setIntegral_mono_set hi (Eventually.of_forall (pth_nn _ _))
      (Eventually.of_forall (ball_subset_ball hr' : ball o r ⊆ ball o R))).trans hh.localPart
    have h₁ := (vol_compare μ o hR hr hD h).trans
      (mul_le_mul_of_nonneg_left hk.1 (vol_pos μ o hr).le)
    rw [mul_rpow hK.le hH.le,← mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hi := annulus hp (add_pos (dim_pos (E := E)) hs) hr hr' hu ht
  have h₀ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ r^σ)
  rw [mul_add] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le hr' hs.le)
    (outside_nn μ p σ u o R)).trans hh.distant
  have h₂ := hh.lower hp hH hu (sub_pos.mpr hp) (expo_ge p)
  have h₃ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ r^(-(dim E+σ))))
    (by positivity : 0 ≤ r^σ)).trans (annulus_cost μ o hR hr hD h hH.le σ p)
  rw [mul_rpow hK.le hH.le]
  refine (h₀.trans (add_le_add h₁ h₃)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hk.2 (by positivity)

end NonLocalLib.Application.E3.Excess

module

public import NonLocalLib.Application.E3ExcessMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Local moments of orders 1 and p−1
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
theorem Control.lower (h : Control μ p σ u o R H)
    (hp : 1 < p) (hH : 0 < H) (hu : Space (μ.restrict (ball o R)) p a u)
    (hb : 0 < b) (hb' : b ≤ expo p) :
    (∫ x in ball o R, |u x|^b ∂μ) ≤ 2*μ.real (ball o R)*H^b := by
  let _ := finite_ball μ o R
  have hi := moment_int hu (expo_pos p) (expo_lt hp).le
  have he := (smaller_moment hu.measurable hb hb' hH hi).2
  rw [Measure.real,Measure.restrict_apply_univ] at he
  refine he.trans ?_
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    h.localPart (by positivity))) ?_
  rw [show (H^b/H^(expo p))*(μ.real (ball o R)*H^(expo p)) =
    μ.real (ball o R)*H^b by field_simp]
  rw [Measure.real]
  exact le_of_eq (by ring)

theorem Control.first (h : Control μ p σ u o R H) (hp : 1 < p)
    (hr : 0 < R) (hH : 0 < H) (hu : Space (μ.restrict (ball o R)) p a u) :
    firstMean μ u o R ≤ 2*H := by
  apply (div_le_iff₀ (vol_pos μ o hr)).mpr
  have hh := h.lower hp hH hu zero_lt_one (expo_one p)
  simp only [rpow_one] at hh
  exact hh.trans_eq (by ring)

omit [BorelSpace E] [Nontrivial E] in
theorem translated_space (hp : 1 < p) (hu : Space (μ.restrict (ball o R)) p a u)
    (c : ℝ) : Space (μ.restrict (ball o R)) p a (delta u c) := by
  let _ := finite_ball μ o R
  exact shift_space hu (zero_lt_one.trans hp) c

end NonLocalLib.Application.E3.Excess

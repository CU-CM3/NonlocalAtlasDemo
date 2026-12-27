module

public import NonLocalLib.Application.E4GainCollect
public import NonLocalLib.Application.E4GainReindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A full energy bound for first increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
def allCost (μ : Measure E) (s q R C : ℝ) :=
  (pairCost μ s q R C + pairCost μ s q R C) +
    (price μ 2 (2*s)*C + price μ 2 (2*s)*C)

def budget (μ : Measure E) (p s q r R g C : ℝ) :=
  gross μ p s q r g (carry μ p (s*p)) ((μ.restrict (ball (0:E) r)).real univ + C)
    (allCost μ s q R C)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem PowerBound.increment (h : PowerBound μ p s q D R C)
    (hu : Normal μ p (s*p) u) (hξ : ξ ≠ 0) (hi : r+‖ξ‖ < R)
    (hj : R+‖ξ‖ < 1) (hQ : H = ‖ξ‖^(D/q)) :
    Mass (μ.restrict (ball (0:E) r)) (fun x => portion q H (diff u ξ x)) C := by
  subst H
  apply standardize (rpow_pos_of_pos (norm_pos_iff.mpr hξ) _)
  rw [← rpow_mul (norm_nonneg _),div_mul_cancel₀ _ h.positive.ne']
  have hh := (h.estimate hu hj)
  exact hh.subset (fun _ => by positivity) (ball_subset_ball (by linarith [norm_nonneg ξ]))

theorem PowerBound.energy (h : PowerBound μ p s q D R C)
    (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hg : 0 < g) (hr : g ≤ r) (hr' : 1/2 ≤ r)
    (hβ : 1 ≤ β) (he : p-2+β = q)
    (hu : Normal μ p (s*p) u) (hξ : ξ ≠ 0) (hi : r+‖ξ‖ < R) (hj : R+‖ξ‖ < 1) :
    let ν := μ.restrict (ball (0:E) (r-2*g))
    Mass (ν.prod ν) (density (q+1) (dim E+s*p) (diff u ξ))
      (budget μ p s q r R g C * ‖ξ‖^(D/q*β)) := by
  have hp' : 1 < p := by linarith
  have hp₀ := zero_lt_one.trans hp'
  have hσ := mul_pos hs hp₀
  have hσ' := mul_lt_of_lt_one_left hp₀ hs'
  have hi' := hi.trans h.upper
  have hr₀ : r < 1 := by linarith [norm_nonneg ξ]
  have h₁ := hu.patch hp' hσ hσ' hr' hi'
  have h₂ := hu.center hp' hσ hσ' hr' hr₀
  have hn := rpow_pos_of_pos (norm_pos_iff.mpr hξ) (D/q)
  have hm := h.increment hu hξ hi hj rfl
  have hw := diff_meas hu.inside.measurable ξ
  have : IsFiniteMeasure (μ.restrict (ball (0:E) r)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have ht := smaller_power hn (zero_le_one.trans hβ) (by linarith : β ≤ q) hw hm
  have hf := row_estimate hs hs' hn.le hw hm
  obtain ⟨hx,hy⟩ := h.both hs hs' hu hi.le
  rw [rpow_mul (norm_nonneg ξ)]
  exact collect hp hs hs' hβ he hn hg hr hr₀.le h₁ h₂ ht ((hx.add hy).add (hf.add hf.swapped))

#print axioms PowerBound.energy

end NonLocalLib.Application.E4.Gain

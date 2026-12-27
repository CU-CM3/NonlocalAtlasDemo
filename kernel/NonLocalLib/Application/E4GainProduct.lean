module

public import NonLocalLib.Application.E4GainAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Extending compact products from a local energy space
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [BorelSpace E] [NormedSpace ℝ E]
def restricted (B : Set E) (p : ℝ) (u : E → ℝ) :=
  B.indicator (fun x => |u x|^p)

def localDensity (B : Set E) (p a : ℝ) (u : E → ℝ) :=
  (B ×ˢ B).indicator (density p a u)

omit [MeasurableSpace E] in
theorem local_nn (B : Set E) (p a : ℝ) (u : E → ℝ) (z : E × E) :
    0 ≤ localDensity B p a u z :=
  indicator_nonneg (fun _ _ => mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)) _

omit [NormedAddCommGroup E] [MeasurableSpace E] in
theorem restricted_nn (B : Set E) (p : ℝ) (u : E → ℝ) (x : E) :
    0 ≤ restricted B p u x :=
  indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _

theorem point_active (hp : 0 < p) (hc : Cut B φ M) (u : E → ℝ)
    (hx : x ∈ B) (y : E) (a : ℝ) :
    density p a (fun x => u x*φ x) (x,y) ≤
      2^p * M^p * (localDensity B p a u (x,y) + gain p a (x-y)*restricted B p u x) := by
  have hM := hc.constant
  have h₀ := hc.osc x y
  have hn : 0 ≤ min ‖x-y‖ 1 := le_min (norm_nonneg _) zero_le_one
  have h₁ : |u x*φ x-u y*φ y| ≤ |u x| * (M*min ‖x-y‖ 1) + |u x-u y| * |φ y| := by
    refine (abs_sub_le _ (u x*φ y) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) le_rfl
  have he := (rpow_le_rpow (abs_nonneg _) h₁ hp.le).trans
    (sum_power hp.le (by positivity) (by positivity))
  rw [mul_rpow (abs_nonneg _) (by positivity),mul_rpow hM hn,
      mul_rpow (abs_nonneg _) (abs_nonneg _)] at he
  refine (mul_le_mul_of_nonneg_left he (rad_nn a (x-y))).trans ?_
  rw [restricted,indicator_of_mem hx,gain,localDensity]
  by_cases hy : y ∈ B
  · rw [indicator_of_mem (show (x,y) ∈ B ×ˢ B from ⟨hx,hy⟩)]
    simp only [density]
    have h₂ := rpow_le_rpow (abs_nonneg _) (show |φ y| ≤ M by
      rw [abs_of_nonneg (hc.pos y)]; exact hc.bound y) hp.le
    linarith only [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ radial a (x-y)*2^p*|u x-u y|^p from
        mul_nonneg (mul_nonneg (rad_nn _ _) (by positivity)) (by positivity))]
  rw [indicator_of_notMem (show (x,y) ∉ B ×ˢ B from fun h => hy h.2),
    hc.support y hy,abs_zero,zero_rpow hp.ne']
  exact le_of_eq (by ring)

end NonLocalLib.Application.E4.Gain

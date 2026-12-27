module

public import NonLocalLib.Application.E4GainBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrable kernel for the error of the cutoff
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
def portion (q H x : ℝ) := (|x| / H)^q

theorem portion_nn (q x : ℝ) (hH : 0 ≤ H) : 0 ≤ portion q H x :=
  rpow_nonneg (div_nonneg (abs_nonneg _) hH) _

theorem portion_mul (q x : ℝ) (hH : 0 < H) : H^q * portion q H x = |x|^q := by
  rw [portion,← mul_rpow hH.le (by positivity),mul_div_cancel₀ _ hH.ne']

def fee (s : ℝ) (z : E) := gain 2 (dim E + 2*s) z
def pairs (s q : ℝ) (u : E → ℝ) (z : E × E) :=
  fee s (z.1-z.2) * portion q (‖z.1-z.2‖^s) (u z.1-u z.2)
def rowsFee (s q H : ℝ) (w : E → ℝ) (z : E × E) :=
  fee s (z.1-z.2) * portion q H (w z.1)

omit [MeasurableSpace E] [BorelSpace E] in
theorem price_eq (hz : z₀ ≠ 0) (p s : ℝ) :
    radial (dim E+s*p) z₀ * ((‖z₀‖^s)^(p-2)*min ‖z₀‖ 1^2) = fee s z₀ := by
  have h := norm_pos_iff.mpr hz
  unfold fee gain radial
  rw [← rpow_mul h.le,← mul_assoc,← rpow_add h,
    show -(dim E+s*p)+s*(p-2) = -(dim E+2*s) by ring,rpow_two]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fee_nn (s : ℝ) (z₀ : E) : 0 ≤ fee s z₀ := gain_pos _ _ _

theorem fee_meas (s : ℝ) : Measurable (fee (E:=E) s) := gain_meas _ _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem fee_flip (s : ℝ) (x y : E) : fee s (x-y) = fee s (y-x) := by
  simp only [fee,gain,radial,norm_sub_rev x y]

omit [MeasurableSpace E] [BorelSpace E] in
theorem pairs_nn (s q : ℝ) (u : E → ℝ) (z : E × E) : 0 ≤ pairs s q u z :=
  mul_nonneg (fee_nn _ _) (portion_nn _ _ (by positivity))

omit [MeasurableSpace E] [BorelSpace E] in
theorem rows_nn (s q : ℝ) (hH : 0 ≤ H) (w : E → ℝ) (z : E × E) :
    0 ≤ rowsFee s q H w z := mul_nonneg (fee_nn _ _) (portion_nn _ _ hH)

end NonLocalLib.Application.E4.Gain

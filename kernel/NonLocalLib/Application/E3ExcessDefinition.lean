module

public import NonLocalLib.Application.E3OscOptimal
public import NonLocalLib.Application.E1OscMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The global excess functional in (1.27)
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

def expo (p : ℝ) := max 1 (p-1)

def delta (u : E → ℝ) (c : ℝ) (x : E) := u x-c

def globalValue (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  average μ (expo p) (delta u (ballMean μ u o R)) o R +
    tailSize μ p σ (delta u (ballMean μ u o R)) o R

/-- Unrooted upper bounds for the local and exterior moments.
The input function may be a translate by any constant. -/
structure Control (μ : Measure E) (p σ : ℝ) (v : E → ℝ) (o : E) (R H : ℝ) : Prop where
  localPart : (∫ x in ball o R, |v x|^(expo p) ∂μ) ≤ μ.real (ball o R) * H^(expo p)
  distant : R^σ * outside μ p σ v o R ≤ H^(p-1)

omit [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem global_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) :
    0 ≤ globalValue μ p σ u o R :=
  add_nonneg (avg_nn _ _ _ _ _) (tail_nn _ _ _ _ _ hR)

theorem expo_one (p : ℝ) : 1 ≤ expo p := le_max_left _ _
theorem expo_lt (hp : 1 < p) : expo p < p := max_lt hp (by linarith)
theorem expo_pos (p : ℝ) : 0 < expo p := zero_lt_one.trans_le (expo_one p)
theorem expo_ge (p : ℝ) : p-1 ≤ expo p := le_max_right _ _

theorem vol_pos (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hr : 0 < r) :
    0 < μ.real (ball o r) := by
  rw [volume_formula μ o hr]
  exact mul_pos (unit_pos μ) (by positivity)

theorem avg_identity (μ : Measure E) [μ.IsAddHaarMeasure] (v : E → ℝ) (o : E)
    (hr : 0 < r) (hq : 0 < q) :
    average μ q v o r ^ q = (∫ x in ball o r, |v x|^q ∂μ) / μ.real (ball o r) := by
  rw [avg_pow hq hr,volume_formula μ o hr]

end NonLocalLib.Application.E3.Excess

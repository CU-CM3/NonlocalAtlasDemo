module

public import NonLocalLib.Application.E3MeasureRecursion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Cost of enlarging a ball for all signs of n − sp
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def enlargement (N p : ℝ) := ((4:ℝ)^N)^((p-1)⁻¹)

theorem enlarge_packet (hN : 0 ≤ N) (hp : 1 < p) (hs : 0 < σ)
    (hr : 0 < r) (ht : 2*r ≤ t) (ht' : t ≤ 4*r) (hF : 0 ≤ F) (h : F ≤ G) :
    packet N p σ r F ≤ enlargement N p * packet N p σ t G := by
  have ht₀ : 0 < t := by linarith
  have hG := hF.trans h
  have h₀ : 1 ≤ t/r := (one_le_div hr).mpr (by linarith)
  have h₁ : t/r ≤ 4 := (div_le_iff₀ hr).mpr ht'
  have h₂ := (rpow_le_rpow_of_exponent_le h₀ (sub_le_self N hs.le)).trans
    (rpow_le_rpow (by positivity) h₁ hN)
  rw [div_rpow ht₀.le hr.le,div_le_iff₀ (by positivity : 0 < r^(N-σ))] at h₂
  unfold packet enlargement
  rw [← mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h h₂ (by positivity) hG).trans_eq (by ring)

end NonLocalLib.Application.E3.MeasureData

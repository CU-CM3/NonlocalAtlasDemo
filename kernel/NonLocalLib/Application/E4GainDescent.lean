module

public import NonLocalLib.Application.E4GainSecond
public import NonLocalLib.Application.E4GainDouble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Recovering first differences without loss in the exponent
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

omit [Nontrivial E]
theorem descent (ht : Twice μ p s q D r g C)
    (hq : 0 < q) (hD : 0 < D) (hr : r < 1)
    (hg : 0 < g) (hg' : r+2*g < 1)
    (he : 0 < ε) (hA : 0 ≤ A) (hb : radiusCap μ q r ≤ A*g^D)
    (hi : twist q ε * 2^D*A + twist q ε⁻¹*C ≤ A)
    (hu : Normal μ p (s*p) u) (hξ : r+‖ξ‖ < 1) :
    Mass (μ.restrict (ball (0:E) r)) (fun x => |diff u ξ x|^q) (A*‖ξ‖^D) := by
  by_cases hz : ξ = 0
  · subst ξ; exact no_jump hq (by positivity) _ _
  have hn := norm_pos_iff.mpr hz
  obtain ⟨n,hh⟩ := pow_unbounded_of_one_lt (g/‖ξ‖) (one_lt_two : (1:ℝ) < 2)
  have h₀ := (div_lt_iff₀ hn).mp hh
  clear hn hh
  induction n generalizing ξ with
  | zero =>
    rw [pow_zero,one_mul] at h₀
    have hc := hu.coarse hq.le hr.le (Subset.refl _) (fun _ => shifted_in hξ.le)
    exact hc.raise (hb.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hg.le h₀.le hD.le) hA))
  | succ n ih =>
    rcases lt_or_ge ‖ξ‖ g with h|h
    · have hh : ξ+ξ ≠ 0 := norm_pos_iff.mp (by
        rw [twice_norm];exact mul_pos two_pos (norm_pos_iff.mpr hz))
      have hh' : r+‖ξ+ξ‖ < 1 := by rw [twice_norm];linarith
      have hd : g < 2^n*‖ξ+ξ‖ := by
        rw [twice_norm,← mul_assoc,← pow_succ]
        exact h₀
      have hx := ih hh' hh hd
      rw [twice_norm] at hx
      exact double_step hq he hu.inside.measurable hx (ht hu hz h) hi
    have hc := hu.coarse hq.le hr.le (Subset.refl _) (fun _ => shifted_in hξ.le)
    exact hc.raise (hb.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hg.le h hD.le) hA))

end NonLocalLib.Application.E4.Gain

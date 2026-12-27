module

public import NonLocalLib.Application.E3MeasureApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Pass a uniform comparison through the limsup of the masses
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

theorem packet_mono (N σ : ℝ) (hp : 1 < p) (hr : 0 < r)
    (hF : 0 ≤ F) (hh : F ≤ A) :
    packet N p σ r F ≤ packet N p σ r A :=
  rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hh (by positivity))
    (inv_nonneg.mpr (sub_nonneg.mpr hp.le))

theorem passage (hp : 1 < p) (hr : 0 < r) (hC : 0 < C) (hB : 0 < B)
    {f g h : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (hn : ∀ j, 0 ≤ h j) (hh : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, h j ≤ F + δ)
    (he : ∀ j, Y ≤ C*(ε*(C*(X+f j)) + B*packet N p σ r (h j) + g j)) :
    Y ≤ C*ε*C*X + C*B*packet N p σ r F := by
  have hp' := sub_pos.mpr hp
  have tc : Continuous (fun t : ℝ => C*(ε*(C*(X+0)) + B*packet N p σ r (F+t) + 0)) := by
    unfold packet;fun_prop (disch := positivity)
  rw [show C*ε*C*X + C*B*packet N p σ r F =
      C*(ε*(C*(X+0)) + B*packet N p σ r (F+0) + 0) by rw [add_zero F];ring]
  apply ge_of_tendsto (tc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply ge_of_tendsto (((((hf.const_add X).const_mul C).const_mul ε).add_const
    (B*packet N p σ r (F+t))).add hg |>.const_mul C)
  filter_upwards [hh t ht] with j hj
  exact (he j).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (packet_mono N σ hp hr (hn j) hj) hB.le) _) _) hC.le)

end NonLocalLib.Application.E3.MeasureData

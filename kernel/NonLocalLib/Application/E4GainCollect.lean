module

public import NonLocalLib.Application.E4GainInterior
public import NonLocalLib.Application.E4GainEarn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From controlled moments to one higher energy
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
def gross (μ : Measure E) (p s q r g A C D : ℝ) :=
  2^(q+1)*(boundaryCost μ p (s*p) r g A*C + cost p g*D)

theorem collect (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1) (hβ : 1 ≤ β)
    (he : p-2+β = q) (hH : 0 < H) (hg : 0 < g) (hr : g ≤ r) (hr' : r ≤ 1)
    (hu : Patch μ p (s*p) u r A) (hv : Patch μ p (s*p) v r A)
    (h₁ : Mass (μ.restrict (ball (0:E) r)) (fun x => |u x-v x|^β) (C*H^β))
    (h₂ : Mass ((μ.restrict (ball (0:E) r)).prod (μ.restrict (ball (0:E) r)))
      (totalFee s q H u v) D) :
    let ν := μ.restrict (ball (0:E) (r-2*g))
    Mass (ν.prod ν) (density (q+1) (dim E+s*p) (u-v)) (gross μ p s q r g A C D*H^β) := by
  have hφ := ramp (0:E) r hg
  have h₀ : 1 < p := by linarith
  have hp' := zero_lt_one.trans h₀
  have ha : 0 ≤ dim E+s*p := add_nonneg (Nat.cast_nonneg _) (by positivity)
  have hi : Integrable (gain p (dim E+s*p)) μ :=
    gain_int μ (lt_add_of_pos_right _ (mul_pos hs hp'))
      (add_lt_add_right (mul_lt_of_lt_one_left hp' hs') _)
  have h₃ := core_bound h₀ hβ ha hg hr hφ hu hv hi h₁
  have h₄ := h₂.scale (mul_nonneg (cost_nn hp g) (rpow_nonneg hH.le β))
  have h := (h₃.add h₄).scale (show 0 ≤ (2:ℝ)^(q+1) by positivity)
  have hb : ∀ᵐ x ∂μ.restrict (ball (0:E) r), |u x-v x| ≤ 2 := by
    filter_upwards [hu.cap,hv.cap] with x h₅ h₆
    exact (abs_sub _ _).trans (by linarith)
  have hm := dens_meas (q+1) (dim E+s*p) (hu.inside.measurable.sub hv.inside.measurable)
  apply cut_square (ball_subset_ball (show r-2*g ≤ r by linarith)) measurableSet_ball
  refine (h.smaller (hm.indicator (measurableSet_ball.prod measurableSet_ball))
    (indicator_nonneg (fun z _ => dens_pos _ _ _ z)) ?_).raise ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hb] with z hx hy
    exact earn hp hβ he hH hg (hr.trans hr') hφ hx hy s
  unfold gross
  exact le_of_eq (by ring)

#print axioms collect

end NonLocalLib.Application.E4.Gain

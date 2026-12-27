module

public import NonLocalLib.Application.E3MeasureResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Strict separation for every p greater than one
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

def Gap (p m k : ℝ) :=
  ∀ x ∈ Icc (-(2*m)) (2*m), k ≤ pressure (p-1) x-pressure (p-1) (x-1/2)

theorem exists_gap (hp : 1 < p) (hm : 0 < m) : ∃ k > (0:ℝ), Gap p m k := by
  have hn := sub_pos.mpr hp
  have hc : Continuous (pressure (p-1)) :=
    ((continuous_rpow_const hn.le).comp (continuous_id.max continuous_const)).sub
      ((continuous_rpow_const hn.le).comp (continuous_id.neg.max continuous_const))
  let F := fun x : ℝ => pressure (p-1) x-pressure (p-1) (x-1/2)
  have hF : Continuous F := hc.sub (hc.comp (continuous_id.sub continuous_const))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -(2*m) ≤ 2*m by linarith)) hF.continuousOn
  exact ⟨F x,sub_pos.mpr (pressure_strict hn (by linarith)),fun _ hy => hx hy⟩

theorem press_div (ht : 0 < t) (p x : ℝ) :
    pressure (p-1) (x/t) = pressure (p-1) x / t^(p-1) := by
  have h (z : ℝ) : max (z/t) 0 = max z 0 / t := by
    rw [← max_div_div_right ht.le,zero_div]
  simp only [pressure,← neg_div,h,div_rpow (le_max_right _ _) ht.le,sub_div]

theorem Gap.scale (hk : Gap p m k) (hp : 1 < p) (ht : 0 < t)
    (ha : |a| ≤ 2*m*t) (hh : t/2 ≤ a-b) :
    k * t^(p-1) ≤ pressure (p-1) a-pressure (p-1) b := by
  have h : a/t ∈ Icc (-(2*m)) (2*m) := by
    rw [mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht,neg_mul]
    exact abs_le.mp ha
  have h' : b/t ≤ a/t-1/2 := by
    rw [le_sub_comm,← sub_div,le_div_iff₀ ht]
    linarith
  have he := (hk _ h).trans (sub_le_sub_left ((pressure_strict (sub_pos.mpr hp)).monotone h') _)
  rwa [press_div ht,press_div ht,← sub_div,le_div_iff₀ (by positivity)] at he

end NonLocalLib.Application.E3.MeasureData

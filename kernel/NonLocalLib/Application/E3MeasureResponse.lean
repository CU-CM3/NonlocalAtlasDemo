module

public import NonLocalLib.Application.E3MeasureSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A saturating odd test with explicit separation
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

def response (b β x : ℝ) := level b β x - level b β (-x)

theorem response_odd (b β x : ℝ) : response b β (-x) = -response b β x := by
  simp only [response,neg_neg,neg_sub]

theorem response_zero (b β : ℝ) : response b β 0 = 0 := by simp [response]

theorem response_top (hβ : 0 < β) (b x : ℝ) : |response b β x| ≤ 1 := by
  rw [response,abs_le]
  constructor <;> linarith [(level_bounds hβ b x).1,(level_bounds hβ b x).2,
    (level_bounds hβ b (-x)).1,(level_bounds hβ b (-x)).2]

theorem response_bounds (hb : 0 < b) (hβ : 0 < β) (h : x ≤ y) :
    response b β x ≤ response b β y ∧ response b β y-response b β x ≤ 2*(β/b)*(y-x) := by
  obtain ⟨hx,hx'⟩ := level_pair hb hβ h
  obtain ⟨hy,hy'⟩ := level_pair hb hβ (neg_le_neg h)
  refine ⟨sub_le_sub hx hy,?_⟩
  unfold response;linarith only [hx',hy']

theorem response_lip (hb : 0 < b) (hβ : 0 < β) (x y : ℝ) :
    |response b β x-response b β y| ≤ 2*(β/b)*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (response_bounds hb hβ h).1),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (response_bounds hb hβ h).2
  rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (response_bounds hb hβ h).1),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (response_bounds hb hβ h).2

theorem separated_levels (hb : 0 < b) (hβ : 0 < β) (hx : 2*b ≤ x)
    (hy : y ≤ x/2) :
    (2^β-1)*(b/x)^β ≤ response b β x-response b β y := by
  have hx' : 0 < x := by linarith
  have h₀ := (response_bounds hb hβ hy).1
  have h₁ := (level_pair hb hβ (show -x ≤ -(x/2) by linarith)).1
  refine le_trans ?_ (sub_le_sub_left h₀ (response b β x))
  rw [response,response,sub_sub_sub_comm]
  refine le_trans (b:=level b β x-level b β (x/2)) ?_ (by linarith only [h₁])
  have h₂ : 1 ≤ x/2/b := (one_le_div hb).mpr (by linarith)
  have h₃ : 1 ≤ x/b := (one_le_div hb).mpr (by linarith)
  rw [level,level,max_eq_left h₃,max_eq_left h₂,sub_sub_sub_cancel_left,
    rpow_neg (by positivity), rpow_neg (by positivity),← inv_rpow (by positivity),← inv_rpow (by positivity),
    show (x/2/b)⁻¹ = 2*(b/x) by field_simp,inv_div,
    mul_rpow two_pos.le (by positivity)]
  exact le_of_eq (by ring)

end NonLocalLib.Application.E3.MeasureData

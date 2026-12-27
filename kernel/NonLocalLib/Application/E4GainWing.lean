module

public import NonLocalLib.Application.E4GainDivide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The weight of interactions across the boundary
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
section
omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E]
def weight (p a : ℝ) (u v : E → ℝ) (y : E) :=
  (shell a 0 y + far p a u 0 y) + (shell a 0 y + far p a v 0 y)

theorem weight_nn (p a : ℝ) (u v : E → ℝ) (y : E) : 0 ≤ weight p a u v y :=
  add_nonneg (add_nonneg (rad_nn _ _) (far_nn _ _ _ _ _))
    (add_nonneg (rad_nn _ _) (far_nn _ _ _ _ _))

def surcharge (p a r g : ℝ) := 2 * (2*(r/g))^a * 2^(p-1)
theorem surcharge_nn (p a r : ℝ) (hr : 0 ≤ r) (hg : 0 ≤ g) : 0 ≤ surcharge p a r g := by
  unfold surcharge; positivity

omit [NormedAddCommGroup E] in
theorem jump (hp : 1 < p) (hx : |u x| ≤ 1) (y : E) :
    |gradient p u x y| ≤ 2^(p-1)*(1 + |u y|^(p-1)) := by
  have h := sub_nonneg.mpr hp.le
  rw [gradient,flux_abs hp]
  refine (E1Admissible.split_bound h (abs_sub (u x) (u y))).trans ?_
  have h₁ := rpow_le_rpow (abs_nonneg _) hx h
  rw [one_rpow] at h₁
  exact mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (by positivity)

end
omit [BorelSpace E] [NormedSpace ℝ E] in
theorem edge_bound (hp : 1 < p) (hβ : 0 < β) (ha : 0 ≤ a)
    (hg : 0 < g) (hr : g ≤ r) (hφ : Ramp 0 r g φ)
    (hx : x ∈ ball (0:E) r) (hy : y ∉ ball (0:E) r)
    (hu : |u x| ≤ 1) (hv : |v x| ≤ 1) :
    |edge p a β u v φ (x,y)| ≤
      surcharge p a r g*(|u x-v x|^β*weight p a u v y) := by
  have hr' := hg.trans_le hr
  have hc := surcharge_nn p a _ hr'.le hg.le
  by_cases h : φ x = 0
  · simp only [edge,crossing,probe,h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,abs_zero]
    exact mul_nonneg hc (mul_nonneg (by positivity) (weight_nn _ _ _ _ _))
  have h₀ := hφ.innerGap x h
  have h₁ := separated ((one_le_div hg).mpr hr) hr' le_rfl ha hx hy
    (by rwa [div_div_cancel₀ hr'.ne'])
  have h₂ := (abs_sub (gradient p u x y) (gradient p v x y)).trans
    (add_le_add (jump hp hu y) (jump hp hv y))
  have h₃ : |probe β u v φ x| ≤ |u x-v x|^β := by
    rw [probe,abs_mul,ImplicitFlow.magnitude hβ,abs_of_nonneg (sq_nonneg (φ x))]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hφ.pos _) (hφ.top _))
  have h₄ : |kernel a x y + kernel a y x| ≤ 2*((2*(r/g))^a*radial a (0-y)) := by
    have he : kernel a y x = kernel a x y := by simp only [kernel,radial,norm_sub_rev y x]
    rw [he,← two_mul,kernel,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rad_nn _ _))]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  simp only [edge,crossing,variation,abs_mul]
  refine (mul_le_mul (mul_le_mul h₄ h₂ (abs_nonneg _) (by
    exact (abs_nonneg _).trans h₄)) h₃ (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans h₄) ((abs_nonneg _).trans h₂))).trans_eq ?_
  unfold weight surcharge shell far
  ring

end NonLocalLib.Application.E4.Gain

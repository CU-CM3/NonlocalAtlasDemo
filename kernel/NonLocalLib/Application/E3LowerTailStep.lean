module

public import NonLocalLib.Application.E3LowerApproach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Cost of increasing a lower level on a smaller ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem step_outside (hp : 1 < p) (hr : 0 < r) (hr' : r ≤ R)
    (hh : Remote μ p (dim E+σ) (minus u)) (hg : Integrable (gain p (dim E+σ)) μ)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) (hd : 0 ≤ d) :
    outside μ p σ (minus (fun y => u y-d)) o r ≤ 2^(p-1)*
      (outside μ p σ (minus u) o R + (r^(-σ)*price μ p σ)*d^(p-1)) := by
  obtain ⟨hi,h⟩ := shell_estimate hr hg o
  have hj := ((hh o r hr).add (hi.mul_const (d^(p-1)))).const_mul ((2:ℝ)^(p-1))
  refine (integral_mono_of_nonneg (Eventually.of_forall (far_nn _ _ _ _)) hj ?_).trans ?_
  · filter_upwards with y
    have h₀ : 0 ≤ minus u y := nonneg _
    have h₁ : |minus (fun y => u y-d) y| ≤ |minus u y| + d := by
      rw [abs_of_nonneg h₀,abs_of_nonneg (show 0 ≤ minus _ _ from nonneg _)]
      refine max_le ?_ (by positivity)
      unfold minus clip
      linarith [le_max_left (-u y) (0:ℝ)]
    have h₂ := (rpow_le_rpow (abs_nonneg _) h₁ (sub_nonneg.mpr hp.le)).trans
      (sum_power (sub_nonneg.mpr hp.le) (abs_nonneg _) hd)
    refine (mul_le_mul_of_nonneg_left h₂ (rad_nn (dim E+σ) (o-y))).trans_eq ?_
    simp only [Pi.add_apply,far,shell]
    ring
  rw [integral_const_mul,Pi.add_def,integral_add (hh o r hr) (hi.mul_const _),integral_mul_const,
    ← negative_fixed hp hr' hn σ]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)

theorem step_tail_power (hp : 1 < p) (hR : 0 < R) (hl : 0 < l) (hl' : l ≤ 1)
    (hh : Remote μ p (dim E+σ) (minus u)) (hg : Integrable (gain p (dim E+σ)) μ)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) (hd : 0 ≤ d) :
    tailSize μ p σ (minus (fun y => u y-d)) o (l*R)^(p-1) ≤
      2^(p-1)*l^σ*tailSize μ p σ (minus u) o R^(p-1) +
        2^(p-1)*price μ p σ*d^(p-1) := by
  have hr := mul_pos hl hR
  have h := step_outside hp hr (mul_le_of_le_one_left hR.le hl') hh hg hn hd
  rw [tail_power hp hr,tail_power hp hR]
  refine (mul_le_mul_of_nonneg_left h (rpow_nonneg hr.le σ)).trans_eq ?_
  rw [rpow_neg hr.le,mul_rpow hl.le hR.le]
  field_simp

end NonLocalLib.Application.E3.Lower

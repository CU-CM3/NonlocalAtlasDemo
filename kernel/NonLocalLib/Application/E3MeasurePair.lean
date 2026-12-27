module

public import NonLocalLib.Application.E3MeasureProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Two moments of a difference with arbitrary positive exponents
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def PairPrice (p K : ℝ) := (2:ℝ)^(expo p)*2 ≤ K^(expo p) ∧ (2:ℝ)^(p-1)*2 ≤ K^(p-1)

theorem choose_pair (hp : 1 < p) : ∃ K > (0:ℝ), PairPrice p K :=
  ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_rpow_atTop (expo_pos p)).eventually (eventually_ge_atTop ((2:ℝ)^(expo p)*2))).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
        (eventually_ge_atTop ((2:ℝ)^(p-1)*2))))).exists

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E]
    [BorelSpace E] [NormedAddCommGroup E] in
theorem pair_integrals (hi : Integrable u ν) (hj : Integrable v ν)
    (h : ∀ x, w x ≤ C*(u x+v x)) (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hu : D*(∫ x, u x ∂ν) ≤ A) (hv : D*(∫ x, v x ∂ν) ≤ A) :
    D*(∫ x, w x ∂ν) ≤ (C*2)*A := by
  have hh := integral_mono_of_nonneg (Eventually.of_forall hw)
    ((hi.add hj).const_mul C) (Eventually.of_forall h)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hi hj] at hh
  refine (mul_le_mul_of_nonneg_left hh hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hv) hc]

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem paired (hu : Profile μ p σ u) (hv : Profile μ p σ v) (hp : 1 < p)
    (hr : 0 < r) (hH : 0 ≤ H) (hK : 0 < K) (hk : PairPrice p K)
    (ha : Control μ p σ u o r H) (hb : Control μ p σ v o r H) :
    Control μ p σ (u-v) o r (K*H) := by
  constructor
  · have h₀ := pair_integrals (A := μ.real (ball o r)*H^expo p) (w := fun x => |(u-v) x|^(expo p))
      (hu.localQ o r hr) (hv.localQ o r hr)
      (fun x => E1Admissible.split_bound (expo_pos p).le (abs_sub (u x) (v x)))
      (fun _ => by positivity) (by positivity) zero_le_one
      (by rw [one_mul]; exact ha.localPart) (by rw [one_mul]; exact hb.localPart)
    rw [one_mul] at h₀
    rw [mul_rpow hK.le hH]
    refine h₀.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk.1
      (show 0 ≤ μ.real (ball o r)*H^expo p by positivity)]
  have h₀ := pair_integrals (w := far p (dim E+σ) (u-v) o)
    (hu.remote o r hr) (hv.remote o r hr)
    (fun x => (mul_le_mul_of_nonneg_left
      (E1Admissible.split_bound (sub_nonneg.mpr hp.le) (abs_sub (u x) (v x)))
      (rad_nn (dim E+σ) (o-x))).trans_eq (by simp only [far];ring))
    (far_nn _ _ _ _) (by positivity) (by positivity) ha.distant hb.distant
  rw [mul_rpow hK.le hH]
  exact h₀.trans (mul_le_mul_of_nonneg_right hk.2 (by positivity))

end NonLocalLib.Application.E3.MeasureData

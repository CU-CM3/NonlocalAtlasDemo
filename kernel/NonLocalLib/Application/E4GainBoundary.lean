module

public import NonLocalLib.Application.E4GainWing
public import NonLocalLib.Application.E4GainMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Controlling both tail terms by the lower moment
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
def boundaryCost (μ : Measure E) (p σ r g A : ℝ) :=
  surcharge p (dim E+σ) r g * (2*(r^(-σ)*price μ p σ + A))

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem bc_nn (μ : Measure E) (p σ : ℝ)
    (hr : 0 < r) (hg : 0 < g) (hA : 0 ≤ A) : 0 ≤ boundaryCost μ p σ r g A :=
  mul_nonneg (surcharge_nn _ _ _ hr.le hg.le)
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity) (price_nn' _ _ _)) hA))

theorem edge_mass (hr : 0 < r) (hu : Patch μ p σ u r A) (hv : Patch μ p σ v r A)
    (hi : Integrable (gain p (dim E+σ)) μ) :
    Mass (μ.restrict (ball (0:E) r)ᶜ) (weight p (dim E+σ) u v)
      (2*(r^(-σ)*price μ p σ + A)) := by
  obtain ⟨hs,he⟩ := shell_estimate hr hi (0:E)
  have h : Mass (μ.restrict (ball (0:E) r)ᶜ) (shell (dim E+σ) 0)
      (r^(-σ)*price μ p σ) := ⟨hs,he⟩
  have hh (w : E → ℝ) (hw : Patch μ p σ w r A) :
      Mass (μ.restrict (ball (0:E) r)ᶜ) (far p (dim E+σ) w 0) A :=
    ⟨hw.remote 0 r hr,hw.tail⟩
  rw [two_mul]
  exact (h.add (hh _ hu)).add (h.add (hh _ hv))

theorem core_bound (hp : 1 < p) (hβ : 1 ≤ β) (ha : 0 ≤ dim E+σ)
    (hg : 0 < g) (hr : g ≤ r) (hφ : Ramp 0 r g φ)
    (hu : Patch μ p σ u r A) (hv : Patch μ p σ v r A)
    (hi : Integrable (gain p (dim E+σ)) μ)
    (hm : Mass (μ.restrict (ball (0:E) r)) (fun x => |u x-v x|^β) C) :
    let ν := μ.restrict (ball (0:E) r)
    Mass (ν.prod ν) (core p (dim E+σ) β u v φ) (boundaryCost μ p σ r g A * C) := by
  let ν := μ.restrict (ball (0:E) r)
  let τ := μ.restrict (ball (0:E) r)ᶜ
  have hr' := hg.trans_le hr
  obtain ⟨hc,he,heq⟩ := subtract_tests hp hβ hu hv hφ hi
  have h := (hm.prod (edge_mass hr' hu hv hi) (fun x => by positivity)
    (weight_nn _ _ _ _)).scale (surcharge_nn p (dim E+σ) _ hr'.le hg.le)
  refine ⟨hc,?_⟩
  rw [heq,← integral_neg]
  refine (integral_mono_ae he.neg h.finite ?_).trans (h.bound.trans_eq ?_)
  · have hb : ∀ᵐ z : E × E ∂ν.prod τ, z ∈ ball (0:E) r ×ˢ (ball (0:E) r)ᶜ := by
      unfold ν τ;rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)
    filter_upwards [hb,Measure.quasiMeasurePreserving_fst.ae hu.cap,
      Measure.quasiMeasurePreserving_fst.ae hv.cap] with z hz h₁ h₂
    exact (neg_le_abs _).trans
      (edge_bound hp (zero_lt_one.trans_le hβ) ha hg hr hφ hz.1 hz.2 h₁ h₂)
  unfold boundaryCost
  ring

end NonLocalLib.Application.E4.Gain

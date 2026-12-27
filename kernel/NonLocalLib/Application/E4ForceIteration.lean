module

public import NonLocalLib.Application.E4ForceTighten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Iterating at radii R divided by successive powers of two
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
structure Scheme (μ : Measure E) (p σ δ γ C D K τ P : ℝ) : Prop where
  expo : 1 < p
  order : 0 < σ
  positive : 0 < δ
  gain₁ : Integrable (gain p (dim E+σ)) μ
  gain₂ : Integrable (gain p (dim E+(σ-δ*(p-1)))) μ
  large : 2 ≤ K
  cover : price μ p (σ-δ*(p-1)) ≤ K^(p-1)
  rates : Decay μ p σ γ C
  constants : Tune δ γ C D K τ P

theorem Scheme.iterate (hs : Scheme μ p σ δ γ C D K τ P)
    (hw : Compared μ p σ δ R U D o u w)
    (hx : x ∈ ball o (R/8)) (hR : 0 < R) (hU : 0 < U) (i : ℕ) :
    Envelope μ w x (precise μ u x) (P*(U/R^δ)) δ ((1/2:ℝ)^i*(R/8)*τ) := by
  have h := hs.constants
  have hp := h.pos
  have ht := h.ratio
  have hW : 0 < U/R^δ := by positivity
  have hH := mul_pos hp hW
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    exact hw.begin hx hR hU hs.positive h
  | succ i ih =>
    let r := (1/2:ℝ)^i*(R/8)
    have hr : 0 < r := by unfold r;positivity
    have hr' : r ≤ R/8 := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hτ : r*τ ≤ r := mul_le_of_le_one_right hr.le (by linarith [h.small])
    have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.order.le
    obtain ⟨v,hv,hb⟩ := hw.near x hx r hr hr'
    have h₀ := ih.flatten hv hs.expo ha hr hH hs.positive hτ hs.gain₁ hs.gain₂
      hs.large hs.cover (mul_le_mul_of_nonneg_right h.top hW.le) hb hs.rates ht h.small
    have hi : ball x (r*τ) ⊆ ball o (R/2) := by
      intro y hy
      rw [mem_ball] at hx hy ⊢
      linarith only [hx,hy,dist_triangle y x o,hR,hτ,hr']
    rw [show (1/2:ℝ)^(i+1)*(R/8)*τ = r*τ/2 by unfold r;rw [pow_succ];ring]
    exact ih.tighten h₀ (hw.equal.mono hi) (mul_pos hr ht) hH hs.positive (h.shrink hr hW)

theorem Scheme.all_radii (hs : Scheme μ p σ δ γ C D K τ P)
    (hw : Compared μ p σ δ R U D o u w)
    (hx : x ∈ ball o (R/8)) (hR : 0 < R) (hU : 0 < U)
    (hr : 0 < r) (hr' : r ≤ R/4) :
    ∀ᵐ y ∂μ.restrict (ball x r), |u y-precise μ u x| ≤ P*(U/R^δ)*r^δ := by
  have h := hs.constants
  have ht := h.ratio
  have hp := h.pos
  have h₀ : Tendsto (fun i : ℕ => (1/2:ℝ)^i*(R/8)*τ) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (R/8)).mul_const τ
  obtain ⟨i,hi⟩ := (h₀.eventually (gt_mem_nhds hr)).exists
  have h₁ := (hs.iterate hw hx hR hU i).inner (by positivity) hs.positive (le_of_lt hi)
  filter_upwards [h₁,ae_restrict_mem measurableSet_ball] with y hy hy'
  have h₂ : y ∈ ball o (R/2) := by
    rw [mem_ball] at hx hy' ⊢
    linarith only [hx,hy',dist_triangle y x o,hR,hr']
  rwa [← hw.equal h₂]

#print axioms Scheme.all_radii

end NonLocalLib.Application.E4.Force

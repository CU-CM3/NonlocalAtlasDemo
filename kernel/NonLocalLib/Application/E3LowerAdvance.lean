module

public import NonLocalLib.Application.E3LowerStepMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Selecting an increment directly from the measured mass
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

/- A small mass is paid for by the current tail. A larger one forces a
positive increment on the half ball by the contrapositive of the mass bound. -/
omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mass_increment (hp : 1 < p) (hc : LocalMass μ p σ L C) (hC : 0 < C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : Integrable f μ) (hf' : ∀ x, 0 ≤ f x)
    (hi : ball o R ⊆ Ω) (hR : 0 < R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) :
    let K := rootCost (dim E) p σ C
    let T := tailSize μ p σ (minus u) o R
    ∃ d : ℝ, 0 ≤ d ∧ (∀ᵐ y ∂μ.restrict (ball o (R/2)), d ≤ u y) ∧
      quota μ p σ f o R ≤ 2*K*T + 4*K*d := by
  intro K T
  have hK : 0 < K := rootCost_pos _ _ _ hC
  have hT : 0 ≤ T := tail_nn _ _ _ _ _ hR
  let Q := quota μ p σ f o R
  rcases le_or_gt Q (2*K*T) with he|he
  · refine ⟨0,le_rfl,ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
      hn,?_⟩
    simpa using he
  have hQ : 0 < Q := (by positivity : 0 ≤ 2*K*T).trans_lt he
  let H := Q/(2*K)
  have hH : 0 < H := by unfold H; positivity
  have ht : T ≤ H := (le_div_iff₀' (by positivity)).mpr he.le
  have h₀ : 2*K*H = Q := by unfold H;field_simp
  refine ⟨H/2,(half_pos hH).le,?_,?_⟩
  · by_contra hh
    have h₁ : Q ≤ K*H := capture_quota hp hc hC hu hf hf' hi hR hH hn ht hh
    linarith
  change Q ≤ _
  linarith [show 0 ≤ K*T by positivity]

structure Pricing (μ : Measure E) (p σ L l C B : ℝ) : Prop where
  orders : Orders μ p σ
  ratio : SmallRatio p σ l
  cost : 0 < C
  localBound : LocalMass μ p σ L C
  extra : 0 < B
  tail : 2*2^(p-1)*price μ p σ ≤ B^(p-1)

theorem pricing (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L) :
    ∃ l C B, Pricing μ p σ L l C B := by
  obtain ⟨l,h⟩ := small_ratio p hs
  obtain ⟨C,hC,hc⟩ := local_mass μ hp hs hs' hl hL
  obtain ⟨B,hB,hb⟩ := pick_power hp (2*2^(p-1)*price μ p σ)
  exact ⟨l,C,B,⟨hp,hs,gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)⟩,
    h,hC,hc,zero_lt_one.trans_le hB,hb⟩

end NonLocalLib.Application.E3.Lower

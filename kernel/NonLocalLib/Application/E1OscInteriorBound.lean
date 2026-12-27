module

public import NonLocalLib.Application.E1OscFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Quantitative seminorm bound with the specified enlarged radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {Q : ℝ≥0∞}

def EstimateAt (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (β W R d : ℝ)
    (u f : E → ℝ) (o : E) : Prop :=
  eLpNorm u ∞ (μ.restrict (ball o (R+d/2))) ≠ ∞ ∧
    BddAbove (quotients (precise μ u) (ball o R) β) ∧
    seminorm (precise μ u) (ball o R) β ^ p ≤ W*rhs μ p σ Q f u o (R+d/2)

theorem Theory.estimate (hc : Theory μ p σ Q θ α C M)
    (hR : 0 < R) (hd : 0 < d) :
    ∃ W > (0:ℝ), ∀ γ, Gamma (dim E) σ p (reciprocal Q) γ →
      ∀ (Ω : Set E) (f u : E → ℝ) (o : E), LocalWeak μ Ω p (dim E+σ) Q f u →
      IsOpen Ω → Ω ≠ univ → closedBall o R ⊆ Ω → d = clearance o R Ω →
      EstimateAt μ p σ Q (beta (dim E) p α γ) W R d u f o := by
  have hr := add_pos hR (half_pos hd)
  obtain ⟨L,hL,h⟩ := hc.fixed hr (half_pos hd)
  refine ⟨L^p*((2:ℝ)^p*2^p),by positivity,?_⟩
  intro γ hγ Ω f u o hu hΩ hΩ' hi he
  have hi' : closedBall o (R+d/2) ⊆ Ω := by
    rw [he]
    exact (enlarged hΩ hΩ' hR hi).2
  obtain ⟨hn,hD,h₀⟩ := h γ hγ Ω f u o hu hΩ hi'
  rw [add_sub_cancel_right] at h₀
  obtain ⟨hb,hp,hs⟩ := h₀.seminorm_le ⟨_,mem_ball_self hR⟩ (mul_pos hL hD).le
  refine ⟨hn,hb,(rpow_le_rpow hp hs (zero_lt_one.trans hc.family.exp).le).trans ?_⟩
  rw [mul_rpow hL.le hD.le,mul_assoc (L^p)]
  exact mul_le_mul_of_nonneg_left (data_power hc.family.exp hr μ σ Q f u o) (by positivity)

#print axioms Theory.estimate

end NonLocalLib.Application.E1.Osc

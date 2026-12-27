module

public import NonLocalLib.Application.E1OscHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Uniform estimates on translated interior balls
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

def expense (μ : Measure E) (p σ R g : ℝ) :=
  price μ p σ + (2*(R/g))^(dim E+σ)

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem large_factor (μ : Measure E) (hp : 1 < p) (σ R g b M : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ expense μ p σ R g ≤ K^(p-1) ∧ M*g^(σ-dim E*b) ≤ K^(p-1) := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr hp)
  exact ((eventually_ge_atTop 1).and ((ht.eventually (eventually_ge_atTop _)).and
    (ht.eventually (eventually_ge_atTop _)))).exists

theorem band_at (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hg : 0 < g) (hx : x ∈ ball o (R-g)) (hu : Remote μ p (dim E+σ) u)
    (hK : 1 ≤ K) (hk : expense μ p σ R g ≤ K^(p-1)) (hD : 0 < D)
    (ht : ∀ᵐ y ∂μ.restrict (ball o R), |u y| ≤ D) (hT : tailSize μ p σ u o R ≤ D) :
    Band μ p σ u x g (K*D) := by
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hi : ball x g ⊆ ball o R := ball_subset_closedBall.trans (enclosed hx)
  have hl : g ≤ R := (sub_pos.mp (dist_nonneg.trans_lt (mem_ball.mp hx))).le
  have hR := hg.trans_le hl
  have ha := add_nonneg (show 0 ≤ dim E from Nat.cast_nonneg _) hs.le
  have h₀ := nearby_tail hp ha hg hx hD.le ht hgain hu
  have h₁ := rpow_le_rpow (tail_nn μ p σ u o hR) hT (sub_nonneg.mpr hp.le)
  rw [tail_power hp hR] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right (rpow_le_rpow hg.le hl hs.le)
    (outside_nn _ _ _ _ _ _)).trans h₁
  have hK' := zero_lt_one.trans_le hK
  refine ⟨?_,?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono hi le_rfl) ht] with y hy
    exact hy.trans (le_mul_of_one_le_left hD.le hK)
  refine (mul_le_mul_of_nonneg_left h₀ (rpow_nonneg hg.le σ)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (allowance_ge μ p σ))
  rw [mul_rpow hK'.le hD.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
  have he : g^σ * (D^(p-1)*(g^(-σ)*price μ p σ)) = price μ p σ * D^(p-1) := by
    rw [rpow_neg hg.le];field_simp
  rw [mul_add,he,expense,add_mul,mul_left_comm (g^σ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity))

end NonLocalLib.Application.E1.Osc

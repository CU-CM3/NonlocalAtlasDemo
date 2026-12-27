module

public import NonLocalLib.Application.E4ForceCaccioppoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The homogeneous comparison bound at half radius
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open Gain

def uniform (μ : Measure E) (p s : ℝ) :=
  1 + (1/2:ℝ)^(s-dim E/p)*(capEnergy μ p (s*p))^(1/p) +
    ((1/2:ℝ)^(s*p)*carry μ p (s*p))^((p-1)⁻¹)

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem uniform_bounds (μ : Measure E) (p s : ℝ) :
    1 ≤ uniform μ p s ∧
    (1/2:ℝ)^(s-dim E/p)*(capEnergy μ p (s*p))^(1/p) ≤ uniform μ p s ∧
    ((1/2:ℝ)^(s*p)*carry μ p (s*p))^((p-1)⁻¹) ≤ uniform μ p s := by
  have h₁ := mul_nonneg (show 0 ≤ (1/2:ℝ)^(s-dim E/p) by positivity)
    (rpow_nonneg (cap_nn μ p (s*p)) (1/p))
  have h₂ := rpow_nonneg (mul_nonneg (show 0 ≤ (1/2:ℝ)^(s*p) by positivity)
    (carry_nn μ p (s*p))) ((p-1)⁻¹)
  unfold uniform
  exact ⟨by linarith,by linarith,by linarith⟩

theorem normal_half (hp : 1 < p) (hs : 0 < s) (hs' : s < 1)
    (hu : Patch μ p (s*p) u 1 1) :
    Normal μ p (s*p) (zoom u 0 (by norm_num : (0:ℝ)<1/2) (uniform μ p s)) := by
  obtain ⟨h₀,h₁,h₂⟩ := uniform_bounds μ p s
  have hH := zero_lt_one.trans_le h₀
  have hR : (0:ℝ)<1/2 := by norm_num
  have hp' := zero_lt_one.trans hp
  have ha : 0 ≤ dim E+s*p := add_nonneg (Nat.cast_nonneg _) (by positivity)
  have hi : ball (0:E) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hg : Integrable (gain p (dim E+s*p)) μ :=
    gain_int μ (lt_add_of_pos_right _ (mul_pos hs hp'))
      (add_lt_add_right (mul_lt_of_lt_one_left hp' hs') _)
  have hw : TestedOn μ p (dim E+s*p) u (ball 0 (1/2)) :=
    fun η hη hc ht => hu.weak η hη hc (ht.trans hi)
  have hc := ae_restrict_of_ae_restrict_of_subset hi hu.cap
  refine ⟨⟨zoom_space (restrict_space hu.inside hi) hR hH (chart_map μ 0 hR),
    zoom_cap hR hH (hc.mono (fun _ hx => hx.trans h₀)),zoom_remote hu.remote _ hR hH,
    tail_cap hp hR hH ?_,zoom_tested hw hR hH⟩,energy_cap hp' hR hH ?_⟩
  · have ht : tailSize μ p (s*p) u 0 1 ≤ 1 := by
      rw [tailSize,one_rpow,one_mul]
      exact rpow_le_one (outside_nn _ _ _ _ _ _) hu.tail (by positivity)
    have he := half_tail hp ha one_pos zero_le_one hu.cap hg hu.remote ht
    rw [one_rpow,one_rpow,one_mul,one_mul] at he
    exact (rpow_le_rpow (mul_nonneg (by positivity) (outside_nn _ _ _ _ _ _))
      (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)).trans h₂
  have he := (half_energy hp ha hu hg).bound
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (integral_nonneg (dens_pos _ _ _)) he (show 0 ≤ 1/p by positivity))
    (by positivity)).trans h₁

end NonLocalLib.Application.E4.Force

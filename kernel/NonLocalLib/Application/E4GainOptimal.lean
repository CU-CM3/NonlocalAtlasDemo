module

public import NonLocalLib.Application.E4GainUndo
public import NonLocalLib.Application.E1OscSeminorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Theorem 5.2 for the homogeneous equation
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
-- claim: E4-t5-2@1
/-- The subcritical exponents of Theorem 5.2, with the full three-term
estimate in the paper's notation. The ambient space and Haar volume
are fixed before choosing the constant. Every open set is allowed,
in particular every bounded open set. The local data condition
with exponent infinity is automatic for the zero right-hand side. -/
theorem higher_holder (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : s ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioo (0:ℝ) (min (s*p/(p-1)) 1)) :
    ∃ L > (0:ℝ), ∀ Ω : Set E, IsOpen Ω → ∀ u : E → ℝ,
      LocalWeak μ Ω p (dim E+s*p) ∞ 0 u →
      precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
      Interior Ω (precise μ u) δ ∧
      ∀ (o : E) (R : ℝ), 0 < R → closedBall o (2*R) ⊆ Ω →
        eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
        HolderOn (precise μ u) (ball o (R/2)) δ
          (L/R^δ*(normOn μ u o R ∞ + R^(s-dim E/p)*frac μ p s u o R +
            tailSize μ p (s*p) u o R)) ∧
        BddAbove (quotients (precise μ u) (ball o (R/2)) δ) ∧
        seminorm (precise μ u) (ball o (R/2)) δ ≤
          L/R^δ*(normOn μ u o R ∞ + R^(s-dim E/p)*frac μ p s u o R +
            tailSize μ p (s*p) u o R) := by
  have hp' : 1 < p := by linarith
  have hp₀ := zero_lt_one.trans hp'
  have hσ := mul_pos hs.1 hp₀
  have hσ' := mul_lt_of_lt_one_left hp₀ hs.2
  obtain ⟨L,hL,h⟩ := unit_bound μ hp hs.1 hs.2 hd.1 hd.2
  refine ⟨L,hL,?_⟩
  intro Ω hΩ u hu
  have he := original_rep hp' hσ hσ' hΩ hu
  have hb (o : E) (R : ℝ) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
      HolderOn (precise μ u) (ball o (R/2)) δ (L/R^δ*height μ p s u o R) :=
    undo_all hp hs.1 hs.2 (fun w hw => (h w hw).2) hΩ hu hR hi
  have hk (o : E) (R : ℝ) (hR : 0 < R) : 0 ≤ L/R^δ*height μ p s u o R :=
    mul_nonneg (by positivity) (height_nn _ _ _ _ _ hR)
  refine ⟨he.1,he.2,?_,?_⟩
  · intro x hx
    obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
    refine ⟨R/2,half_pos hR,_,add_pos_of_nonneg_of_pos (hk x R hR) zero_lt_one,?_⟩
    intro y hy z hz
    exact (hb x R hR hi y hy z hz).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity))
  intro o R hR hi
  have hi' := (closedBall_subset_closedBall (by linarith : R ≤ 2*R)).trans hi
  have hq : Allowed (dim E) (s*p) ∞ := by
    unfold Allowed;split
    · exact ENNReal.ofReal_lt_top
    exact le_top
  have h₀ := hb o R hR hi'
  have h₁ := h₀.seminorm_le ⟨o,mem_ball_self (half_pos hR)⟩ (hk o R hR)
  exact ⟨(hu.bounded hp' hσ hσ' hq hΩ hR hi').1,h₀,h₁.1,h₁.2.2⟩

#print axioms higher_holder

end NonLocalLib.Application.E4.Gain

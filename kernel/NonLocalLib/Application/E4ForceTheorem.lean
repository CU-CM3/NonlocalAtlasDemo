module

public import NonLocalLib.Application.E4ForceData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Interior Hölder exponents with a source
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
-- claim: E4-t1-4@1
/-- Theorem 1.4, including the estimate on the ball of radius R/8.
The constant is fixed before choosing the data exponent. The local
boundedness in the paper follows here from Theorem 3.2. Only openness
is needed for this interior statement. The ambient space and its Haar
measure are fixed, in particular Euclidean space with Lebesgue measure. -/
theorem source_holder (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : s ∈ Ioo (0:ℝ) 1) (hd : 0 < δ) :
    ∃ M > (0:ℝ), ∀ Q : ℝ≥0∞, Allowed (dim E) (s*p) Q →
      δ < min ((s*p-dim E*reciprocal Q)/(p-1)) 1 →
      ∀ Ω : Set E, IsOpen Ω → ∀ f u, LocalWeak μ Ω p (dim E+s*p) Q f u →
        precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
        Interior Ω (precise μ u) δ ∧
        ∀ (o : E) (R : ℝ), 0 < R → closedBall o (4*R) ⊆ Ω →
          eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
          HolderOn (precise μ u) (ball o (R/8)) δ
            (M/R^δ * (normOn μ u o R ∞ + tailSize μ p (s*p) u o R +
              (R^(s*p-dim E*reciprocal Q)*normOn μ f o R Q)^((p-1)⁻¹))) ∧
          BddAbove (quotients (precise μ u) (ball o (R/8)) δ) ∧
          seminorm (precise μ u) (ball o (R/8)) δ ≤
            M/R^δ * (normOn μ u o R ∞ + tailSize μ p (s*p) u o R +
              (R^(s*p-dim E*reciprocal Q)*normOn μ f o R Q)^((p-1)⁻¹)) := by
  by_cases h : δ < min (s*p/(p-1)) 1
  · obtain ⟨L,hl,hj,γ,C,K,τ,P,hp'⟩ := params μ hp hs hd h
    have hP := hp'.constants.pos
    refine ⟨P*2^δ,by positivity,?_⟩
    intro Q hq hd' Ω hΩ f u hu
    have hb (o : E) (R : ℝ) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :=
      hp'.on_ball hp hs hl hj hq hd' hu hΩ hR hi
    have he : Shrinks μ Ω u := by
      intro x hx
      obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
      exact (hb x R hR hi).2.2
    have hn (o : E) (R : ℝ) (hR : 0 < R) :
        0 ≤ P*2^δ/R^δ*sizeAt μ p (s*p) Q f u o R :=
      mul_nonneg (by positivity) (size_nn _ _ _ _ _ _ _ hR)
    refine ⟨he.equal,he.continuous,?_,?_⟩
    · intro x hx
      obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
      refine ⟨R/8,by positivity,_,add_pos_of_nonneg_of_pos (hn x R hR) one_pos,?_⟩
      intro y hy z hz
      exact ((hb x R hR hi).2.1 y hy z hz).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity))
    intro o R hR hi
    have hi' := (closedBall_subset_closedBall (show R ≤ 4*R by linarith)).trans hi
    obtain ⟨hm,hb',_⟩ := hb o R hR hi'
    have h₁ := hb'.seminorm_le ⟨o,mem_ball_self (by positivity)⟩ (hn o R hR)
    exact ⟨hm,hb',h₁.1,h₁.2.2⟩
  refine ⟨1,one_pos,?_⟩
  intro Q _ hd'
  exact (h (hd'.trans_le (theta_le (show 0 ≤ dim E from dim_pos.le) (by linarith)
    (s*p) Q))).elim

#print axioms source_holder

end NonLocalLib.Application.E4.Force

module

public import NonLocalLib.Application.E4ForcePointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The three data terms and the estimate on B(R/8)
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
def sizeAt (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (f u : E → ℝ) (o : E) (R : ℝ) :=
  normOn μ u o R ∞ + tailSize μ p σ u o R +
    (R^(σ-dim E*reciprocal Q)*normOn μ f o R Q)^((p-1)⁻¹)

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem size_nn (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (f u : E → ℝ) (o : E) (hR : 0 < R) :
    0 ≤ sizeAt μ p σ Q f u o R :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg (tail_nn _ _ _ _ _ hR))
    (rpow_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) _)

theorem Scheme.on_ball (h : Scheme μ p (s*p) δ γ C (comparison μ p (s*p) δ L) K τ P)
    (hp : 2 ≤ p) (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < L) (hj : Jump μ p L)
    (hq : Allowed (dim E) (s*p) Q) (hd : δ < theta (dim E) (s*p) p Q)
    (hu : LocalWeak μ Ω p (dim E+s*p) Q f u) (hΩ : IsOpen Ω)
    (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
    eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
      HolderOn (precise μ u) (ball o (R/8)) δ (P*2^δ/R^δ * sizeAt μ p (s*p) Q f u o R) ∧
      ∀ ε > (0:ℝ), ∃ r > (0:ℝ), RangeAt μ u o r ε := by
  have hp' := h.expo
  have hσ' := mul_lt_of_lt_one_left (zero_lt_one.trans hp') hs.2
  have hd' := (lt_div_iff₀ (sub_pos.mpr hp')).mp (lt_min_iff.mp hd).1
  obtain ⟨hQ,_⟩ := hq.bounds dim_pos h.order
  obtain ⟨hn,hx⟩ := hu.bounded hp' h.order hσ' hq hΩ hR hi
  have h₁ : 0 ≤ normOn μ u o R ∞ := ENNReal.toReal_nonneg
  have h₂ := tail_nn μ p (s*p) u o hR
  have h₃ := rpow_nonneg (mul_nonneg (show 0 ≤ R^(s*p-dim E*reciprocal Q) by positivity)
    (show 0 ≤ normOn μ f o R Q from ENNReal.toReal_nonneg)) ((p-1)⁻¹)
  have h₄ := size_nn μ p (s*p) Q f u o hR
  have hb (U : ℝ) (hU : 0 < U) (hh : sizeAt μ p (s*p) Q f u o R ≤ U) :
      ∃ w, Compared μ p (s*p) δ R U (comparison μ p (s*p) δ L) o u w := by
    unfold sizeAt at hh
    exact compare hu hp hs hR hi hQ hU
      (hx.mono fun _ hy => hy.trans (by linarith only [hh,h₂,h₃]))
      (by linarith only [hh,h₁,h₃]) (by linarith only [hh,h₁,h₂]) h.positive hd'.le hl hj
  refine ⟨hn,?_,?_⟩
  · intro x hx' y hy'
    have h₀ := remove_height h₄ (Y:=|precise μ u x-precise μ u y|) (K:=P*2^δ/R^δ*dist x y^δ)
    refine le_trans (h₀ ?_) (le_of_eq (by ring))
    intro U hU hh
    obtain ⟨w,hw⟩ := hb U hU hh
    exact (h.points hw hR hU x hx' y hy').trans_eq (by ring)
  have hU := add_pos_of_nonneg_of_pos h₄ one_pos
  obtain ⟨w,hw⟩ := hb _ hU (le_add_of_nonneg_right zero_le_one)
  exact fun _ he => h.vanish hw hR hU he

#print axioms Scheme.on_ball

end NonLocalLib.Application.E4.Force

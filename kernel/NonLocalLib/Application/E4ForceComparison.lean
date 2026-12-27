module

public import NonLocalLib.Application.E4ForceFinancing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Uniform comparison on every interior ball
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
structure Compared (μ : Measure E) (p σ δ R U D : ℝ) (o : E) (u w : E → ℝ) : Prop where
  bound : ∀ᵐ y ∂μ, |w y| ≤ U
  equal : EqOn w u (ball o (R/2))
  near : ∀ x ∈ ball o (R/8), ∀ r : ℝ, 0 < r → r ≤ R/8 →
    ∃ v, Replacement μ p (dim E+σ) (ball x r) w v ∧
      ∀ᵐ y ∂μ.restrict (ball x r), |w y-v y| ≤ D*(U/R^δ)*r^δ

def comparison (μ : Measure E) (p σ δ L : ℝ) := allowanceAt L δ*multiplier p (reserve μ p σ)

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem comparison_pos (μ : Measure E) (p σ : ℝ) (hd : 0 < δ) (hl : 0 < L) :
    0 < comparison μ p σ δ L :=
  mul_pos (allowance_pos hl hd) (multiplier_pos p (reserve_nn μ p σ))

theorem compare (hu : LocalWeak μ Ω p (dim E+s*p) Q f u) (hp : 2 ≤ p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) (hq : 1 ≤ Q)
    (hU : 0 < U) (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U)
    (ht : tailSize μ p (s*p) u o R ≤ U)
    (hf : (R^(s*p-dim E*reciprocal Q)*normOn μ f o R Q)^((p-1)⁻¹) ≤ U)
    (hd : 0 < δ) (hd' : δ*(p-1) ≤ s*p-dim E*reciprocal Q)
    (hl : 0 < L) (hj : Jump μ p L) :
    ∃ w, Compared μ p (s*p) δ R U (comparison μ p (s*p) δ L) o u w := by
  have hp' : 1 < p := by linarith
  have hσ := mul_pos hs.1 (zero_lt_one.trans hp')
  have hσ' := mul_lt_of_lt_one_left (zero_lt_one.trans hp') hs.2
  have ha := add_nonneg (Nat.cast_nonneg (Module.finrank ℝ E) (α:=ℝ)) hσ.le
  have hg : Integrable (gain p (dim E+s*p)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ) (add_lt_add_right hσ' _)
  obtain ⟨w,hw⟩ := cutoff hu hp' ha hR hi hq hU.le hx ht hg
  have hb := finance hp' (reserve_nn μ p (s*p)) hR hU ENNReal.toReal_nonneg
    (reciprocal_pos Q) (reciprocal_le hq) hd' hf
  refine ⟨w,hw.bound,hw.equal,?_⟩
  intro x hxo r hr hro
  have hin : ball x r ⊆ ball o (R/4) := by
    intro y hy
    rw [mem_ball] at hxo hy ⊢
    linarith only [hxo,hro,hy,dist_triangle y x o]
  obtain ⟨v,hv⟩ := replace_on hp' hs hw.global x r
  have her : Residual μ p (dim E+s*p) (reciprocal Q) (normOn μ f o R Q)
      (reserve μ p (s*p)*U^(p-1)*R^(-(s*p))) (ball x r) w :=
    fun η S d hη hm hS => hw.error η S d hη hm (hS.trans hin)
  refine ⟨v,hv,?_⟩
  have h := hv.close hp hσ hd hr (by linarith) hl hj hw.global her hb
  exact h.mono (fun _ hy => hy.trans_eq (by unfold comparison;ring))

#print axioms compare

end NonLocalLib.Application.E4.Force

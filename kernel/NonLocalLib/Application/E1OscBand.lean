module

public import NonLocalLib.Application.E1OscFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · An interval and a tail bound invariant under reduction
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

structure Band (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R H : ℝ) : Prop where
  near : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ H
  far : R^σ * outside μ p σ u o R ≤ allowance μ p σ * H^(p-1)

def Step (μ : Measure E) (p σ L θ α b M : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) (o : E) (R H F β : ℝ),
    Solution μ Ω p (dim E+σ) L K f u → ball o R ⊆ Ω → 0 < R → 0 < H → β ≤ α →
    Band μ p σ u o R H → Source (μ.restrict (ball o R)) b F f →
    M*R^(σ-dim E*b)*F ≤ H^(p-1) →
    ∃ c : ℝ, Band μ p σ (fun x => u x-c) o (θ*R) (θ^β*H)

theorem Fraction.step (h : Fraction μ p σ ε θ α) (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (hg : dim E*b < σ) (hP : 1 ≤ P)
    (hc : Reduce μ p σ L (reserve μ p σ) ε b P) :
    Step μ p σ L θ α b (P / (ε/2)^(p-1)) := by
  intro Ω K f u o R H F β hu hi hR hH hb hB hf hF
  have he := h.epos
  have he' := h.emax
  have hθ := h.pos
  have h₀ : 0 < 4*θ*R := by positivity
  have h₁ : 4*θ*R ≤ R := mul_le_of_le_one_left hR.le h.small
  have h₂ : (4*θ*R)^σ * outside μ p σ u o R ≤ (ε*H)^(p-1) := by
    rw [mul_rpow (by positivity : 0 ≤ 4*θ) hR.le,mul_assoc,mul_rpow he.le hH.le]
    refine (mul_le_mul_of_nonneg_left hB.far (by positivity : 0 ≤ (4*θ)^σ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.tail (by positivity)
  have h₃ : P*R^(σ-dim E*b)*F ≤ (ε*H/2)^(p-1) := by
    rw [show ε*H/2 = ε/2*H by ring,mul_rpow (by positivity) hH.le]
    field_simp at hF ⊢
    linarith only [hF]
  obtain ⟨c,hc',hnear⟩ := hc.interval hp hs hs' hg hP he he' hu hH h₀ h₁ hi hB.near h₂ hf h₃
  rw [show 4*θ*R/4 = θ*R by ring] at hnear
  have hr := h.rate_le hb
  have h₄ : (θ*R)^σ * outside μ p σ u o R ≤ H^(p-1) := by
    have h₅ : θ*R ≤ 4*θ*R := by nlinarith
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h₅ hs.le)
      (outside_nn _ _ _ _ _ _)).trans (h₂.trans ?_)
    exact rpow_le_rpow (by positivity) (by nlinarith) (sub_nonneg.mpr hp.le)
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hfar := move_tail hp (mul_pos hθ hR) (mul_le_of_le_one_left hR.le h.lt_one.le)
    hH hc' hu.tail hB.near h₄ hgain
  refine ⟨c,hnear.mono (fun x hx => hx.trans (mul_le_mul_of_nonneg_right hr hH.le)),hfar.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (half_pos hH).le ?_ (sub_nonneg.mpr hp.le))
    (zero_le_one.trans (allowance_ge _ _ _)))⟩
  have hu' : 1/2 ≤ θ^β := by linarith
  nlinarith

end NonLocalLib.Application.E1.Osc

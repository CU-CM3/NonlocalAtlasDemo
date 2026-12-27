module

public import NonLocalLib.Application.E1OscMass
public import NonLocalLib.Application.E1OscFee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · A moment estimate forced by low values on the annulus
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

theorem low_moment (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hR : 0 < R) (hin : ball o R ⊆ Ω)
    (hV : 0 < V) (hm : MeasurableSet S) (hS : S ⊆ (ball o R)ᶜ)
    (hs : S ⊆ ball o (2*R)) (hlow : ∀ y ∈ S, u y ≤ -V) (hmass : capacity μ R ≤ μ.real S)
    (hh : 0 < h) (htop : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h)
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hF : R^(σ-dim E*b)*F ≤ h^(p-1))
    (hT : R^σ*outer μ p σ u o R ≤ T₀*h^(p-1)) :
    bonus μ p σ * V^(p-1) * moment μ (ball o (R/2)) p 0 u ≤
      fee μ p σ L T₀ * R^(dim E) * h^p * h^(p-1) := by
  let _ := finite_ball μ o R
  let φ := hat o R (R/4)
  let w := multiplier p (above u 0) φ
  let W := ∫ x in ball o R, w x ∂μ
  have hg : 0 < R/4 := by positivity
  have hc := ramp o R hg
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hσ.le
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ) (add_lt_add_right hσ' _)
  have he := hu.balance hp le_rfl le_rfl (by norm_num : (1:ℝ) ≤ 4) hR le_rfl
    (half_le_self hR.le) hc ha hV hm hS hs hlow hin hgain
  have h₀ : 0 ≤ amount (μ.restrict (ball o R)) p σ (product (above u 0) φ) :=
    integral_nonneg fun z => mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)
  have hp' := zero_lt_one.trans hp
  have hn (x : E) : 0 ≤ w x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hW : 0 ≤ W := integral_nonneg hn
  have hi := space_integrable (test_space hp le_rfl hg hc (hu.inside _ _ hin) hgain).2 hp
  have h₁ := on_inner hp hh hR hc htop hi
  have h₂ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h₀).trans he)
    (rpow_nonneg hR.le σ)
  have hle : ∀ᵐ x ∂μ.restrict (ball o R), w x ≤ h :=
    htop.mono fun _ hx => mult_le hp' hh hc hx
  have h₃ := claim_fee hp (zero_le_one.trans hu.contrast) hR hh
    (integral_nonneg (trunc_pos _ _ _)) (moment_top hp' hh hR htop)
    (height_bound hn hR hle) (outer_nn _ _ _ _ _ _) hT
    (force_bound hR hh hb hb' hf hF hn hle)
  have h₄ := (claim_credit hR hV hW hmass p σ).trans (h₂.trans h₃)
  refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (bonus_pos μ p σ).le
    (rpow_nonneg hV.le _))).trans ?_
  rw [mul_comm (h^(p-1)) _,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₄ (by positivity)

#print axioms low_moment

end NonLocalLib.Application.E1.Osc

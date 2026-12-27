module

public import NonLocalLib.Application.E1OscBalance
public import NonLocalLib.Application.E1OscLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · The budget for a positive tail up to a fixed factor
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

theorem Solution.budgeted [Nontrivial E] (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hin : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H)
    (hT : R^σ * outer μ p σ u o (R/2) ≤ T₀*H^(p-1)) :
    Budgeted μ p σ (cost μ p σ L T₀) R H u f o := by
  intro r d t k φ hd hk ht hr' hr hc
  have hp' := zero_lt_one.trans hp
  have hL := zero_le_one.trans hu.contrast
  have hd' := zero_lt_one.trans_le hd
  have hh : 0 < t-k := ht.symm ▸ div_pos hH hd'
  have hl := (sub_pos.mp hh).le
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.le
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hi : ball o r ⊆ Ω := (ball_subset_ball hr).trans hin
  have h := hu.balance hp hk hl hd hR hr hr' hc ha (V := 1) one_pos
    MeasurableSet.empty (empty_subset _) (empty_subset _) (by simp) hi hgain
  simp only [measureReal_empty,mul_zero,add_zero] at h
  have hs₀ := hu.inside o r hi
  have hw := (test_space hp (hk.trans hl) (div_pos hR hd') hc hs₀ hgain).2
  have hW := w_integral hp hk hh hc hs₀ hw
  rw [ht] at hW
  have hn : 0 ≤ (∫ x in ball o r, multiplier p (above u t) φ x ∂μ) :=
    integral_nonneg fun x => mul_nonneg (nonneg _) (rpow_nonneg (hc.pos x) _)
  have h₁ := (mul_le_mul_of_nonneg_left (outer_mono hp hu o (half_pos hR) hr')
    (rpow_nonneg hR.le σ)).trans hT
  have h₂ := fit_loss hL hd' hH hR hn (outer_nn _ _ _ _ _ _) hW h₁ (dim E)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bulk_cancel hp hR hd μ σ)
    (show 0 ≤ moment μ (ball o r) p k u from integral_nonneg (trunc_pos _ _ _))) hL
  refine h.trans (add_le_add_left ?_ _)
  unfold cost
  have h₄ : 0 < (2:ℝ)^p := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₂ h₄.le,mul_le_mul_of_nonneg_left h₃ h₄.le]

#print axioms Solution.budgeted

end NonLocalLib.Application.E1.Osc

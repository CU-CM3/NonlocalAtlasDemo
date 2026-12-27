module

public import NonLocalLib.Application.E2HarnackPay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · An inward step using the moment of order p−1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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
theorem descend (h : Scheme μ p σ (cost μ p σ L 1) D Z) (hD : 32 ≤ D)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*r) ⊆ Ω) (hr : 0 < r) (hH : 0 < H)
    (hG : 1 < G) (hg : jump (dim E) p Z ≤ G^(p-1))
    (hP : 1 ≤ P) (hk : G*2^(dim E) ≤ unit μ p Z D*P^(p-1))
    (hJ : (∫ x in ball o (2*r), |u x|^(p-1) ∂μ) ≤ (2*r)^(dim E) * H^(p-1))
    (hT : (2*r)^σ * outside μ p σ u o (2*r/4) ≤ H^(p-1))
    (i : ℕ) (hh : ∀ᵐ x ∂μ.restrict (ball o (inner r (i+1))), |u x| ≤ G^(i+1)*(P*H)) :
    ∀ᵐ x ∂μ.restrict (ball o (inner r i)), |u x| ≤ G^i*(P*H) := by
  have hG' := zero_lt_one.trans hG
  have hP' := zero_lt_one.trans_le hP
  have hle : H ≤ G^i*(P*H) := (le_mul_of_one_le_left hH.le hP).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG.le))
  have ht := inner_ge hr (i+1)
  have ht' := hr.trans_le ht
  have ht₀ : inner r (i+1) ≤ 2*r := by linarith [inner_le hr (i+1)]
  obtain ⟨hτ,hτ',hd⟩ := inner_step hr hD i
  have hj₀ := interpolate_pm hp ht₀ (by positivity) (hu.inside o _ hin) hh
  have hj₁ := (hj₀.trans (mul_le_mul_of_nonneg_left hJ (by positivity))).trans
    (pay h.pos hr ht hG hg hP hk hH i)
  have hf := remote_mono hu.tail o (by positivity : 0 < 2*r/4)
    (by linarith : 2*r/4 ≤ inner r (i+1)/2)
  have hf' := (mul_le_mul (rpow_le_rpow ht'.le ht₀ hs.le) hf
    (outside_nn _ _ _ _ _ _) (by positivity)).trans (hT.trans
      (rpow_le_rpow hH.le hle (sub_nonneg.mpr hp.le)))
  have h' := (h.raise (zero_lt_one.trans hp) (scale_ge h.pos i)).both hp hs hs' hu
    ((ball_subset_ball ht₀).trans hin) ht' (hH.trans_le hle) hτ hτ' hd hj₁ hf'
  rwa [div_mul_cancel₀ _ ht'.ne'] at h'

end NonLocalLib.Application.E2.Harnack

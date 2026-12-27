module

public import NonLocalLib.Application.E1OscRatioSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Reducing the height on a quarter ball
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

def Reduce (μ : Measure E) (p σ L T ε b P : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) (o : E) (R H F : ℝ) (S : Set E),
    Solution μ Ω p (dim E+σ) L K f u →
    ball o R ⊆ Ω → 0 < R → 0 < H → MeasurableSet S →
    S ⊆ (ball o R)ᶜ → S ⊆ ball o (2*R) →
    (∀ y ∈ S, u y ≤ -(H/2)) → capacity μ R ≤ μ.real S →
    (∀ᵐ x ∂μ.restrict (ball o R), u x ≤ ε*H) →
    Source (μ.restrict (ball o R)) b F f →
    R^σ*outer μ p σ u o (R/4) ≤ T*(ε*H)^(p-1) →
    P*R^(σ-dim E*b)*F ≤ (ε*H/2)^(p-1) →
    ∀ᵐ x ∂μ.restrict (ball o (R/4)), u x ≤ ε*H/2

theorem prepare (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (hT : 0 ≤ T₀) (hL : 0 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ b : ℝ, 0 ≤ b → b ≤ 1 → dim E*b < σ →
      ∃ P : ℝ, 1 ≤ P ∧ Reduce μ p σ L T₀ ε b P := by
  obtain ⟨l,hl,h₀⟩ := small_bound μ hp hs hs'
    (mul_nonneg hT (show 0 ≤ (2:ℝ)^(p-1) by positivity)) L
  obtain ⟨ε,he,he',hc⟩ := calibrated μ hp hl hL hT σ
  refine ⟨ε,he,he',?_⟩
  intro b hb hb' hg
  obtain ⟨P,hP,hsmall⟩ := h₀ b hb' hg
  refine ⟨P,hP,?_⟩
  intro Ω K f u o R H F S hu hin hR hH hm hS hS' hlow hm' htop hf htail hF
  have hh := mul_pos he hH
  have h₂ : R^σ*outer μ p σ u o R ≤ T₀*(ε*H)^(p-1) :=
    (mul_le_mul_of_nonneg_left (outer_mono hp hu o (by positivity : 0 < R/4)
      (by linarith : R/4 ≤ R)) (rpow_nonneg hR.le σ)).trans htail
  have h₃ : R^(σ-dim E*b)*F ≤ (ε*H)^(p-1) := by
    have := hf.nonneg
    refine le_trans ?_ (hF.trans (rpow_le_rpow (half_pos hh).le (half_le_self hh.le)
      (sub_nonneg.mpr hp.le)))
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hP
  have h₄ := hc.apply hR hH he (low_moment hp hs hs' hb hb' hu hR hin
    (half_pos hH) hm hS hS' hlow hm' hh htop hf h₃ h₂)
  have hle : ball o (R/2) ⊆ ball o R := ball_subset_ball (half_le_self hR.le)
  rw [show R/4 = R/2/2 by ring] at htail ⊢
  refine hsmall Ω K f u o (R/2) (ε*H/2) F hu (hle.trans hin) (half_pos hR)
    (half_pos hh) (hf.shrink hle measurableSet_ball) ?_ ?_ h₄
  · refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (half_pos hR).le (half_le_self hR.le)
      hs.le) (outer_nn _ _ _ _ _ _)).trans (htail.trans_eq ?_)
    rw [div_rpow hh.le (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have := hf.nonneg
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (half_pos hR).le (half_le_self hR.le) (sub_pos.mpr hg).le)
    (zero_le_one.trans hP)) hf.nonneg).trans hF

#print axioms prepare

end NonLocalLib.Application.E1.Osc

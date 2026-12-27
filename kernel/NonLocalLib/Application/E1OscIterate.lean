module

public import NonLocalLib.Application.E1OscUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Contraction on every ball including intermediate radii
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

def RangeAt (μ : Measure E) (u : E → ℝ) (o : E) (r A : ℝ) :=
  ∃ c : ℝ, ∀ᵐ x ∂μ.restrict (ball o r), |u x-c| ≤ A

theorem Step.iterate (hc : Step μ p σ L θ α b M) (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1) (hβ : β ≤ α) (hg : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H) (hB : Band μ p σ u o R H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : M*R^(σ-dim E*b)*F ≤ H^(p-1)) (i : ℕ) :
    ∃ c : ℝ, Band μ p σ (fun x => u x-c) o (θ^i * R) ((θ^i)^β*H) := by
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  induction i with
  | zero =>
    exact ⟨0,by simpa only [pow_zero,Real.one_rpow,one_mul,sub_zero] using hB⟩
  | succ i ih =>
    obtain ⟨c,hc'⟩ := ih
    have h₀ : 0 < θ^i := pow_pos hθ _
    have h₁ : θ^i ≤ 1 := pow_le_one₀ hθ.le hθ'.le
    have hb : ball o (θ^i * R) ⊆ ball o R := ball_subset_ball (mul_le_of_le_one_left hR.le h₁)
    have hu' := hu.shift hp hgain c
    obtain ⟨z,hz⟩ := hc Ω K₀ f _ o (θ^i*R) _ F β hu' (hb.trans hi)
      (mul_pos h₀ hR) (mul_pos (rpow_pos_of_pos h₀ _) hH) hβ hc'
      (hf.shrink hb measurableSet_ball) (scale_data h₀ h₁ hg hH hR hF)
    refine ⟨c+z,?_⟩
    rw [pow_succ',mul_rpow hθ.le h₀.le,mul_assoc,mul_assoc]
    simpa only [sub_sub] using hz

theorem Step.ranges (hc : Step μ p σ L θ α b M) (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1) (hβ : β ≤ α) (hg : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H) (hB : Band μ p σ u o R H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : M*R^(σ-dim E*b)*F ≤ H^(p-1)) (hb : 0 < β) (hr : 0 < r) (hr' : r ≤ R) :
    RangeAt μ u o r (θ^(-β)*(r/R)^β*H) := by
  obtain ⟨i,h₀,h₁⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hR) ((div_le_one hR).mpr hr') hθ hθ'
  obtain ⟨c,hc'⟩ := hc.iterate hp hs hs' hθ hθ' hβ hg hu hi hR hH hB hf hF i
  have hi' : ball o r ⊆ ball o (θ^i*R) := ball_subset_ball ((div_le_iff₀ hR).mp h₁)
  have he : (θ^i)^β ≤ θ^(-β)*(r/R)^β := by
    rw [rpow_neg hθ.le,le_inv_mul_iff₀ (rpow_pos_of_pos hθ _),← mul_rpow hθ.le (by positivity),
      ← pow_succ']
    exact rpow_le_rpow (by positivity) h₀.le hb.le
  refine ⟨c,?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hi' le_rfl) hc'.near] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right he hH.le)

#print axioms Step.ranges

end NonLocalLib.Application.E1.Osc

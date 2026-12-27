module

public import NonLocalLib.Application.E3MeasureAbsorb
public import NonLocalLib.Application.E3MeasureTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Estimating the average through the local source mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def packet (N p σ R F : ℝ) := (F/R^(N-σ))^((p-1)⁻¹)

def multiplier (V N p σ k L : ℝ) :=
  (2*(L*L)/(V*coefficient V N p σ k))^((p-1)⁻¹)

theorem packet_nn (N p σ : ℝ) (hR : 0 < R) (hF : 0 ≤ F) : 0 ≤ packet N p σ R F := by
  unfold packet;positivity

theorem mult_pos (hV : 0 < V) (hk : 0 < k) (hm : 0 < margin N p σ) (hL : 0 < L) :
    0 < multiplier V N p σ k L := by
  have hh := coefficient_pos hV hk hm
  unfold multiplier;positivity

theorem divide_mass (hp : 1 < p) (hR : 0 < R) (hA : 0 < A) (hV : 0 < V) (hF : 0 ≤ F)
    (hk : 0 < k) (hm : 0 < margin N p σ)
    (he : V*R^N*A^(expo p)*(coefficient V N p σ k*R^(-σ)*A^(p-1-expo p)) ≤
      2*(L*L*F)) :
    A ≤ multiplier V N p σ k L * packet N p σ R F := by
  have hc := coefficient_pos hV hk hm
  rw [combine_powers hR hA] at he
  have h₀ := (le_div_iff₀' (by positivity)).mpr he
  have h := rpow_le_rpow (by positivity) h₀ (show 0 ≤ (p-1)⁻¹ by positivity)
  rw [← rpow_mul hA.le,mul_inv_cancel₀ (sub_pos.mpr hp).ne',rpow_one] at h
  unfold multiplier packet
  rw [← mul_rpow (div_nonneg (mul_nonneg two_pos.le (mul_self_nonneg L))
    (mul_pos hV hc).le) (by positivity)]
  refine h.trans_eq ?_
  congr 1
  field_simp

theorem average_bound (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hA : 0 < A)
    (hM : 0 < M) (hm : 0 < margin (dim E) p σ)
    (hK : Frame μ (dim E+σ) (contrast L) K₀) (hg : Gap p (64*M) k) (hk : 0 < k)
    (hu : Space μ p (dim E+σ) u) (hv : Replacement μ p (dim E+σ) K₀ (ball o (R/2)) u v)
    (hs : Limited μ (ball o R) K₀ p u (L*L*F)) (hF : 0 ≤ F)
    (he : A = average μ (expo p) (u-v) o R) (h₀ : globalValue μ p σ u o R ≤ M*A) :
    A ≤ multiplier (unitVol μ) (dim E) p σ k L * packet (dim E) p σ R F := by
  have hw : Space μ p (dim E+σ) (u-v) := by
    have hh : E1Variation.line u v (-1) = u-v := by
      funext x;simp [E1Variation.line,sub_eq_add_neg]
    rw [← hh]
    exact E1Variation.line_mem hp hu hv.energy _
  let c := ballMean μ u o R
  have h₁ := translated_space hp (localize hu (ball o R)) c
  have h₂ := moment_int (localize hw (ball o R)) (expo_pos p) (expo_lt hp).le
  have h₃ := moment_int h₁ (expo_pos p) (expo_lt hp).le
  have h₄ := Moment.of_average hw.measurable h₂ hR (expo_pos p) he.symm.le
  have h₅ : Moment μ (expo p) (delta u c) o R (M*A) :=
    ⟨h₁.measurable,h₃,(Control.of_global hp hR h₀).localPart⟩
  have h := total hp ha hR hA hM hm hK hg hk hu hv hs h₄ h₅ he
  have hb := absorb_terms (expo_one p) (vol_pos μ o hR) hA hM (rate_pos μ hk hm hR hA) h
  rw [volume_formula μ o hR] at hb
  exact divide_mass hp hR hA (unit_pos μ) hF hk hm hb

#print axioms average_bound

end NonLocalLib.Application.E3.MeasureData

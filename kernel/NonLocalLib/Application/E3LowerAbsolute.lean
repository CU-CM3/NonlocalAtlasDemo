module

public import NonLocalLib.Application.E3LowerPaymentPair
public import NonLocalLib.Application.E3LowerInvoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Both signs of the weak integrand are controlled
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def work (p β c : ℝ) (K : E → E → ℝ) (u φ : E → ℝ) :=
  test K (gradient p u) (probe p β c u φ)

theorem absolute_bound (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d)
    (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hr : r ≤ R) (hφ : Ramp o r (R/8) φ)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hi : ball o R ⊆ Ω)
    (hf : ∀ x, 0 ≤ f x) (hg : Integrable (gain p (dim E+σ)) μ)
    (hb₀ : Integrable (bill p (dim E+σ) L β d o R r u) (μ.prod μ)) :
    let F := work p β c K₀ u φ
    Integrable F (μ.prod μ) ∧
    (∫ z, F z ∂μ.prod μ) = ∫ x, f x * probe p β c u φ x ∂μ ∧
    (∫ z, |F z| ∂μ.prod μ) ≤ 4 * ∫ z, bill p (dim E+σ) L β d o R r u z ∂μ.prod μ := by
  intro F
  let b := bill p (dim E+σ) L β d o R r u
  have hL := zero_le_one.trans hu.contrast
  have ht := (ball_subset_ball hr).trans hi
  obtain ⟨hc,hc',_⟩ := hd.range hb
  obtain ⟨h₀,h₁,h₂⟩ := probe_space hp hb hb' hc hc' hφ (hu.inside o r ht) hg
  have h₃ := probe_pos p hb hc hc' hφ u
  obtain ⟨h₄,h₅⟩ := hu.weak _ h₀ h₁ (h₂.trans ht) h₃
  refine ⟨h₄,h₅,?_⟩
  have h₆ : 0 ≤ ∫ z, F z ∂μ.prod μ :=
    h₅.symm ▸ integral_nonneg (fun x => mul_nonneg (hf x) (h₃ x))
  have h₇ : Integrable (fun z : E × E => b z.swap) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).integrable_comp_of_integrable hb₀
  have h₈ := integral_mono_ae h₄.abs (((hb₀.add h₇).const_mul 2).sub h₄)
    (pair_control hp hb hb' hd ha hL hR hr hφ hn hu.elliptic)
  rw [Pi.sub_def,integral_sub ((hb₀.add h₇).const_mul 2) h₄,integral_const_mul,Pi.add_def,integral_add hb₀ h₇,
    integral_prod_swap] at h₈
  change 0 ≤ ∫ z, test K₀ (gradient p u) (probe p β c u φ) z ∂μ.prod μ at h₆
  unfold F work
  unfold b at h₈
  linarith only [h₆,h₈]

end NonLocalLib.Application.E3.Lower

module

public import NonLocalLib.Application.E3LowerOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Product-space comparison without assuming symmetry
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

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem pair_control (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hR : 0 < R) (hr : r ≤ R) (hφ : Ramp o r (R/8) φ)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) (hk : Elliptic μ a L K₀) :
    let F := test K₀ (gradient p u) (probe p β c u φ)
    let b := bill p a L β d o R r u
    ∀ᵐ z ∂μ.prod μ, |F z| ≤ 2*(b z+b z.swap)-F z := by
  intro F b
  have hn' := (ae_restrict_iff' measurableSet_ball).mp hn
  filter_upwards [hk, Measure.quasiMeasurePreserving_fst.ae hn',
    Measure.quasiMeasurePreserving_snd.ae hn'] with z hK hx hy
  obtain ⟨x,y⟩ := z
  have h₁ := bill_nn hp hb hL hR o a d r u (x,y)
  have h₂ := bill_nn hp hb hL hR o a d r u (y,x)
  change 0 ≤ b (x,y) at h₁
  change 0 ≤ b (y,x) at h₂
  have he : F (x,y) ≤ b (x,y)+b (y,x) := by
    rcases le_total (u y) (u x) with h | h
    · exact (ordered hp hb hb' hd ha hL hR hr hφ hx hy h hK).trans
        (le_add_of_nonneg_right h₂)
    have hK' : shell a y x ≤ K₀ x y ∧ K₀ x y ≤ L*shell a y x := by
      unfold shell radial
      rw [norm_sub_rev]
      exact hK
    have h₃ := ordered hp hb hb' hd ha hL hR hr hφ hy hx h hK'
    refine le_trans (le_of_eq ?_) (h₃.trans (le_add_of_nonneg_left h₁))
    simp only [F,test,gradient,PowerTest.swap p (u x) (u y)]
    ring
  change |F (x,y)| ≤ 2*(b (x,y)+b (y,x))-F (x,y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end NonLocalLib.Application.E3.Lower

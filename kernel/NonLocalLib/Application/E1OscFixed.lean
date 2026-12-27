module

public import NonLocalLib.Application.E1OscSeminorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A constant uniform in the critical auxiliary exponent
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

variable {Q : ℝ≥0∞}

theorem Theory.fixed (hc : Theory μ p σ Q θ α C M)
    (hR : 0 < R) (hg : 0 < g) :
    ∃ L > (0:ℝ), ∀ γ, Gamma (dim E) σ p (reciprocal Q) γ →
      ∀ (Ω : Set E) (f u : E → ℝ) (o : E), LocalWeak μ Ω p (dim E+σ) Q f u →
      IsOpen Ω → closedBall o R ⊆ Ω →
      eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
      0 < dataSize μ p σ Q f u o R ∧
      HolderOn (precise μ u) (ball o (R-g)) (beta (dim E) p α γ)
        (L*dataSize μ p σ Q f u o R) := by
  have h := hc.family
  obtain ⟨K,hK,hk,hf⟩ := large_factor μ h.exp σ R g (reciprocal Q) M
  have hK' := zero_lt_one.trans_le hK
  have ht := h.pos
  let A := 2*θ^(-α)*max 1 ((2/g)^α)
  have ha : 0 < A := by unfold A;positivity
  refine ⟨A*K,mul_pos ha hK',?_⟩
  intro γ hγ Ω f u o hu hΩ hi
  obtain ⟨hn,hb⟩ := hu.bounded h.exp h.order h.upper hc.allowed hΩ hR hi
  obtain ⟨hβ,hβ',h₁⟩ := hc.rates hγ
  have hs := hu.inner (add_nonneg dim_pos.le h.order.le) hR hi
  have h₀ := hc.source hu hR hi
  obtain ⟨hD,hU,hT,hF⟩ := total_parts h.exp h₀.nonneg
    (show 0 ≤ normOn μ u o R ∞ from ENNReal.toReal_nonneg) (tail_nn μ p σ u o hR)
  have he := hc.forcing.estimate h.exp h.order h.upper h.pos h.contraction hβ hβ' h₁ hs
    (Subset.refl _) hg hD hK hk hf (hb.mono (fun _ hx => hx.trans hU)) hT h₀ hF
  refine ⟨hn,hD,?_⟩
  intro x hx y hy
  refine (he x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc A]
  exact mul_le_mul_of_nonneg_right (slope_uniform h.pos h.contraction hg hβ hβ')
    (mul_pos hK' hD).le

theorem Theory.interior (hc : Theory μ p σ Q θ α C M)
    (hγ : Gamma (dim E) σ p (reciprocal Q) γ)
    (hu : LocalWeak μ Ω p (dim E+σ) Q f u) (hΩ : IsOpen Ω) :
    Interior Ω (precise μ u) (beta (dim E) p α γ) := by
  intro o ho
  obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds ho)
  obtain ⟨L,hL,he⟩ := hc.fixed hR (half_pos hR)
  obtain ⟨_,hD,h⟩ := he γ hγ Ω f u o hu hΩ hi
  exact ⟨R-R/2,sub_pos.mpr (half_lt_self hR),_,mul_pos hL hD,h⟩

end NonLocalLib.Application.E1.Osc

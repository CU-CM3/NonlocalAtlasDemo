module

public import NonLocalLib.Application.E7FifthEndpoints43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The first finite-interval entropy inequality

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
The source addresses the finite-interval estimate (4.3) on pp. 12 and 19–20.
This proof starts with smooth approximations and stated convergence assumptions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

open Entropy E6Continue.Spectral Dissipation
variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}


-- claim: E7-t4-1@1
/-- Finite-time part (4.2)–(4.3), conditional on a smooth scheme with
pointwise a.e. convergence and endpoint exponential controls. Derives
the entropy budget and lower semicontinuity, including L² representatives.
Does not construct the scheme or claim an infinite-time bound. -/
theorem theorem41_entropy (hs : Orders E s) (hA : 0 < A) (ha : 0 < a)
    (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁)
    (hL : 0 ≤ L) (h₀ : ∀ i, ∀ᵐ x, F i 0 x ≤ L) :
    FiniteSlice (U 0) ∧ FiniteSlice (U T) ∧
    (∫ x, U T x) = (∫ x, U 0 x) ∧ (∀ᵐ x, U T x ≤ L) ∧
    ∃ W₀ : ℝ → Waves E, (∀ᵐ t ∂clock T, ⇑(W₀ t) =ᵐ[volume] complexify (U t)) ∧
      (∀ᵐ t ∂clock T, Integrable (fractional (2-2*s) (W₀ t))) ∧
      Integrable (waveTotal s W₀) (clock T) ∧
        (∫ t, waveTotal s W₀ t ∂clock T) + plain (U T) ≤ plain (U 0) := by
  obtain ⟨W₀,hw⟩ := h.choose hs ha hL h₀
  have hm (t : ℝ) : Measurable (U t) := h.meas.comp (measurable_const.prodMk measurable_id)
  exact ⟨h.start.finite hA ha h.limit h.pos h.small (hm 0),
    h.finish.finite hA ha h.limit h.pos h.small (hm T),
    h.mass ha,h.le hs hL h₀,W₀,hw,h.spectral hs hA ha hw⟩

#print axioms theorem41_entropy

end NonLocalLib.Application.E7Fifth

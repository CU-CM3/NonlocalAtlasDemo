module

public import NonLocalLib.Application.E7FifthPairLimit43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Finite-interval entropy after the regularization limit

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Pass from smooth equations to (4.3) using the endpoint tails and
an almost everywhere convergent subsequence. The limiting jump cost
is deduced, without assuming a bound on the limiting energy.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

theorem Approximation.cost (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁)
    (hs : Orders E s) (hA : 0 < A) (ha : 0 < a) :
    Integrable (density s U) ((clock T).prod (pairs E)) ∧
      (∫ p, density s U p ∂(clock T).prod (pairs E)) + plain (U T) ≤ plain (U 0) := by
  have hT := (h.strips 0).path.length
  have h₀ := h.start.entropy_tendsto hA ha h.limit h.pos h.small (fun i =>
    (h.strips i).path.endpoint (regular _ (h.pos i)) ⟨le_rfl,hT.le⟩)
  have h₁ := h.finish.entropy_tendsto hA ha h.limit h.pos h.small (fun i =>
    (h.strips i).path.endpoint (regular _ (h.pos i)) ⟨hT.le,le_rfl⟩)
  have he (i : ℕ) := (h.strips i).joint hs (h.visc i) (h.pos i)
  have hp := pass_budget (fun i => (he i).1) (fun _ => density_nn hs _)
    (density_meas s h.meas) (density_nn hs _) (density_limit _ h.spacetime)
    (fun i => (he i).2) (h₀.sub h₁)
  exact ⟨hp.1,le_sub_iff_add_le.mp hp.2⟩

theorem Approximation.mass (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁) (ha : 0 < a) :
    (∫ x, U T x) = ∫ x, U 0 x := by
  have hT := (h.strips 0).path.length
  have h₀ := h.start.mass_tendsto ha (fun i => (h.strips i).path.int _ ⟨le_rfl,hT.le⟩)
  have h₁ := h.finish.mass_tendsto ha (fun i => (h.strips i).path.int _ ⟨hT.le,le_rfl⟩)
  exact tendsto_nhds_unique h₁ (h₀.congr' (Eventually.of_forall fun i => (h.strips i).mass.symm))

theorem Approximation.le (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁)
    (hs : Orders E s) (hL : 0 ≤ L) (h₀ : ∀ i, ∀ᵐ x, F i 0 x ≤ L) :
    ∀ᵐ x, U T x ≤ L :=
  h.finish.upper (fun i => (h.strips i).maximum hs (h.visc i) (h.pos i) hL (h₀ i))

#print axioms Approximation.cost

end Entropy

end NonLocalLib.Application.E7Fifth

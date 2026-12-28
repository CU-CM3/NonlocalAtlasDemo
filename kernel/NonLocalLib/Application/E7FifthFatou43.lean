module

public import NonLocalLib.Application.E7FifthBound43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A real-valued upper budget passed through Fatou

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
A pointwise limit of the dissipation densities and a convergent
sequence of upper bounds suffice. Integrability of the limit follows
from the very same estimate.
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

theorem pass_budget {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {budget : ℕ → ℝ} {b : ℝ}
    (hi : ∀ i, Integrable (f i) ν) (hn : ∀ i, ∀ x, 0 ≤ f i x)
    (hg : Measurable g) (hg' : ∀ x, 0 ≤ g x)
    (hf : ∀ᵐ x ∂ν, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hb : ∀ i, (∫ x, f i x ∂ν) ≤ budget i) (ht : Tendsto budget atTop (𝓝 b)) :
    Integrable g ν ∧ (∫ x, g x ∂ν) ≤ b := by
  have h₀ : 0 ≤ b := ge_of_tendsto' ht (fun i => (integral_nonneg (hn i)).trans (hb i))
  let F (i : ℕ) (x : X) := ENNReal.ofReal (f i x)
  have h' (i : ℕ) : (∫⁻ x, F i x ∂ν) ≤ ENNReal.ofReal (budget i) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i))]
    exact ENNReal.ofReal_le_ofReal (hb i)
  have hm (i : ℕ) : AEMeasurable (F i) ν := (hi i).aemeasurable.ennreal_ofReal
  have hl : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ENNReal.ofReal b := by
    apply le_trans _ (ENNReal.tendsto_ofReal ht).liminf_eq.le
    apply le_trans _ (liminf_le_liminf (Eventually.of_forall h'))
    apply le_trans _ (lintegral_liminf_le' hm)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have hg₀ : 0 ≤ᵐ[ν] g := Eventually.of_forall hg'
  have hg₁ := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg₀).mp
    (hl.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hg₁ hg₀] at hl
  exact ⟨hg₁,(ENNReal.ofReal_le_ofReal_iff h₀).mp hl⟩

#print axioms pass_budget

end Entropy

end NonLocalLib.Application.E7Fifth

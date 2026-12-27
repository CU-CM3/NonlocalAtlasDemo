module

public import NonLocalLib.Application.E4BoundOneSide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Both signs and the essential supremum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem size_neg (μ : Measure E) (p σ b F τ : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :
    size μ p σ b F τ (fun x => -u x) o R = size μ p σ b F τ u o R := by
  simp only [size,average,tailSize,outside,far,abs_neg]

theorem both_sides [Nontrivial E] (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hD : 2 ≤ D) (hD' : 4/(1-τ) ≤ D) (hZ : 1 ≤ Z)
    (hscl : ∀ d, D ≤ d → Works μ p σ b τ Z d)
    (hR : 0 < R) (hτ : 0 < τ) (hτ' : τ < 1) (hin : ball o R ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u)
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hC : 1 ≤ C) (hc : 2*(D^Z)^(dim E)*D^p ≤ C^p) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), |u x| ≤ C*size μ p σ b F τ u o R := by
  have hu₁ := one_side hp hs hs' hb hg hD hD' hZ hscl hR hτ hτ' hin hu hf hC hc
  have hu₂ := one_side hp hs hs' hb hg hD hD' hZ hscl hR hτ hτ' hin hu.neg hf.neg hC hc
  rw [size_neg] at hu₂
  filter_upwards [hu₁,hu₂] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy,hx⟩

theorem ess_bound [Nontrivial E] (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hD : 2 ≤ D) (hD' : 4/(1-τ) ≤ D) (hZ : 1 ≤ Z)
    (hscl : ∀ d, D ≤ d → Works μ p σ b τ Z d)
    (hR : 0 < R) (hτ : 0 < τ) (hτ' : τ < 1) (hin : ball o R ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u)
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hC : 1 ≤ C) (hc : 2*(D^Z)^(dim E)*D^p ≤ C^p) :
    eLpNorm u ∞ (μ.restrict (ball o (τ*R))) ≤
      ENNReal.ofReal (C * size μ p σ b F τ u o R) := by
  rw [eLpNorm_exponent_top hu.localSpace.measurable.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs] using
    both_sides hp hs hs' hb hg hD hD' hZ hscl hR hτ hτ' hin hu hf hC hc

#print axioms ess_bound

end NonLocalLib.Application.E4.Bound

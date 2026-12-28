module

public import NonLocalLib.Application.E7FifthLimit43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Recovering spectral energy from a finite jump cost

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
This is the converse to the calibration used in the whole-time
argument. No positive-time smoothing of the limit is needed.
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

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

open E6Conservation

theorem reverse {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 2) (hb : b+2 = exponent E σ)
    (hv : ⇑w =ᵐ[volume] complexify u)
    (hj : Integrable (fun p => coefficient E σ * diff b u p) (pairs E)) :
    Integrable (fractional σ w) ∧
      (∫ p, coefficient E σ * diff b u p ∂pairs E) = ∫ ξ, fractional σ w ξ := by
  have hT : MeasurePreserving (shear E) (pairs E) (pairs E) :=
    measurePreserving_add_prod volume volume
  have hp : Integrable (fun p => coefficient E σ * diff b u (shear E p)) (pairs E) :=
    hT.integrable_comp_of_integrable hj
  have hi : Integrable (term σ w) (pairs E) := by
    refine (integrable_prod_iff (term_meas _ _).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · apply Eventually.of_forall
      intro z
      apply ((gap hv z).1.const_mul (coefficient E σ * radial (exponent E σ) z)).congr
      apply Eventually.of_forall
      intro ξ
      simp only [term]
      ring
    apply hp.integral_prod_left.congr
    apply Eventually.of_forall
    intro z
    simp only [Real.norm_of_nonneg (term_nn hσ _ _),section_eq hv hb,integral_const_mul]
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall (vertical hσ w)),?_⟩
  have hh : (∫ ξ, fractional σ w ξ) = ∫ p, term σ w p ∂pairs E := by
    rw [integral_prod_symm _ hi]
    simp_rw [vertical hσ]
  rw [hh,← hT.integral_comp (shear E).measurableEmbedding,integral_prod _ hp,
    integral_prod _ hi]
  simp_rw [section_eq hv hb,integral_const_mul]

theorem Approximation.spectral (h : Approximation s T A a m d B₀ U F V₀ G₁ W₁)
    (hs : Orders E s) (hA : 0 < A) (ha : 0 < a)
    (hw : ∀ᵐ t ∂clock T, ⇑(W₀ t) =ᵐ[volume] complexify (U t)) :
    (∀ᵐ t ∂clock T, Integrable (fractional (2-2*s) (W₀ t))) ∧
    Integrable (waveTotal s W₀) (clock T) ∧
      (∫ t, waveTotal s W₀ t ∂clock T) + plain (U T) ≤ plain (U 0) := by
  obtain ⟨hi,hb⟩ := h.cost hs hA ha
  have he : ∀ᵐ t ∂clock T, Integrable (fractional (2-2*s) (W₀ t)) ∧
      (∫ p, density s U (t,p) ∂pairs E) = waveTotal s W₀ t := by
    filter_upwards [hw,hi.prod_right_ae] with t ht ht'
    exact reverse hs.power exponents ht ht'
  have hh : (fun t => ∫ p, density s U (t,p) ∂pairs E) =ᵐ[clock T] waveTotal s W₀ :=
    he.mono (fun _ ht => ht.2)
  refine ⟨he.mono fun _ ht => ht.1,hi.integral_prod_left.congr hh,?_⟩
  rw [integral_prod _ hi,integral_congr_ae hh] at hb
  exact hb

#print axioms Approximation.spectral

end Entropy

end NonLocalLib.Application.E7Fifth

module

public import NonLocalLib.Application.E6ContinueFourierConstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Theorems 8.1 and 8.3 in the Fourier normalization

A. de Pablo, F. Quirós, A. Rodríguez and J. L. Vázquez,
arXiv:1104.0306v1 (2011), pp. 3, 8, 17, 23 and 27.
The ambient finite-dimensional real inner-product space with its
canonical volume can be specialized to Euclidean space of any positive
dimension. The multiplier of the bilinear form is |2πξ|^σ in Mathlib's
frequency convention. No normalization constant is left as a parameter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

/-- The whole-space critical-power condition. The extra integrability
is only required at and below the threshold. The exponent p may be ∞. -/
def InitialData (m σ : ℝ) (f : State E) :=
  m ≤ max ((finrank ℝ E : ℝ) - σ) 0 / (finrank ℝ E : ℝ) →
    ∃ p : ℝ≥0∞, ENNReal.ofReal ((1-m)*(finrank ℝ E : ℝ)/σ) < p ∧
      MemLp (⇑f) p volume

omit [Nontrivial E] in
theorem data_admissible (hf : InitialData m σ f) : Admissible volume m σ f := by
  intro hm
  obtain ⟨p,hp,hi⟩ := hf hm
  let q := (1-m)*(finrank ℝ E : ℝ)/σ
  by_cases ht : p = ⊤
  · subst p
    let u : bounded (volume : Measure E) := ⟨f,hi⟩
    refine ⟨max 1 (q+1),(lt_add_one q).trans_le (le_max_right _ _),?_⟩
    exact E6StepIteration.initial_finite (le_max_left _ _) u
  have h0 : p ≠ 0 := (lt_of_le_of_lt bot_le hp).ne'
  have hq : q < p.toReal := by
    rcases le_or_gt 0 q with h|h
    · have he : (ENNReal.ofReal q).toReal < p.toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ht).mpr hp
      rwa [ENNReal.toReal_ofReal h] at he
    exact h.trans_le ENNReal.toReal_nonneg
  refine ⟨p.toReal,hq,?_⟩
  simpa only [Real.norm_eq_abs] using hi.integrable_norm_rpow h0 ht

-- claim: E6-t8-1@1
/-- Theorem 8.1. Every weak solution of the stated problem has the
positive-time L∞(L¹) derivative of Definition 6.1. The additional
Radon-derivative hypothesis in the paper is unnecessary for this
comparison proof. The input is any weak trajectory, including those
whose initial data need not satisfy the existence theorem. -/
theorem strong_of_weak (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (h : FourierWeak hσ m f U) : FourierStrong hσ m f U := by
  have hs := Distribution.strong_of_form hσ (coefficient_pos hσ) hm h.form
  exact ⟨h,hs.velocity⟩

-- claim: E6-t8-3@1
/-- Theorem 8.3. Existence for all signed data in the two stated
ranges. The pressure is |u|^(m−1)u, the energy space is the completion
of compact smooth tests in the weighted Fourier norm, and the equation
is checked against every compact C¹ spacetime test on positive times. -/
theorem exists_strong (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (f : State E) (hf : InitialData m σ f) :
    ∃ U, FourierStrong hσ m f U := by
  obtain ⟨U,hU⟩ := existence (μ := (volume : Measure E)) hσ (coefficient_pos (E := E) hσ) hm f (data_admissible hf)
  exact ⟨U,strong_of_weak hσ hm (from_construction hσ hm hU.1)⟩

#print axioms strong_of_weak
#print axioms exists_strong

end Spectral

end NonLocalLib.Application.E6Continue

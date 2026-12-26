module

public import NonLocalLib.Application.E6ContinueFourierResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniqueness, existence, and positive-part contraction

Every weak solution with the compact Fourier test identity coincides
with the same implicit flow. The identification makes no assumptions
about the solution's boundedness or time derivative.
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

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

theorem FourierWeak.identify (h : FourierWeak hσ m f U) (hm : 0 < m)
    (hT : BoundedFlow (bond E σ) m J T) (t : ℝ≥0) :
    U t = T.evolve t f := by
  rcases t.coe_nonneg.eq_or_lt with he | ht
  · have h0 : t = 0 := NNReal.coe_eq_zero.mp he.symm
    rw [h0,T.zero,h.initial]
  obtain ⟨_,hi⟩ := h.form.input
  have he := hi.identify hσ (coefficient_pos hσ) hm hT ht
  simpa only [Real.toNNReal_coe,Real.toNNReal_zero,h.initial] using he

-- claim: E6-t6-1@1
/-- Theorem 6.1, arXiv:1104.0306v1 p. 16. The comparison argument
also works below the critical exponent whenever both solutions exist. -/
theorem weak_unique (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hu : FourierWeak hσ m f U) (hv : FourierWeak hσ m f V) : U = V := by
  obtain ⟨_,_,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E := E) hσ) hm
  exact funext fun t => (hu.identify hm hT t).trans (hv.identify hm hT t).symm

-- claim: E6-t2-1@1
/-- Theorem 2.1, p. 4. All signed L¹ data above the critical exponent. -/
theorem unique_weak_above (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hm : max ((finrank ℝ E : ℝ) - σ) 0 / (finrank ℝ E : ℝ) < m) (f : State E) :
    ∃! U, FourierWeak hσ m f U := by
  have h0 : 0 < m := lt_of_le_of_lt (div_nonneg (le_max_right _ _) (by positivity)) hm
  have hf : InitialData m σ f := fun hn => (not_le.mpr hm hn).elim
  obtain ⟨U,hU⟩ := exists_strong hσ h0 f hf
  exact ⟨U,hU.toFourierWeak,fun _ hV => weak_unique hσ h0 hV hU.toFourierWeak⟩

-- claim: E6-t2-3@1
/-- Theorem 2.3, p. 6. At and below m*, the hypothesis includes
the extra p moment, with the strict threshold in the statement. -/
theorem unique_strong_below (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hm : m ∈ Ioc (0:ℝ) (max ((finrank ℝ E : ℝ) - σ) 0 / (finrank ℝ E : ℝ)))
    (f : State E) {p : ℝ≥0∞}
    (hp : ENNReal.ofReal ((1-m)*(finrank ℝ E : ℝ)/σ) < p) (hf : MemLp (⇑f) p volume) :
    ∃! U, FourierStrong hσ m f U := by
  obtain ⟨U,hU⟩ := exists_strong hσ hm.1 f (fun _ => ⟨p,hp,hf⟩)
  exact ⟨U,hU,fun _ hV => weak_unique hσ hm.1 hV.toFourierWeak hU.toFourierWeak⟩

-- claim: E6-t6-2@1
/-- Theorem 6.2, p. 17, equation (6.1). This holds for all m > 0,
including the initial time and both signs of the initial data. -/
theorem positive_part (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hu : FourierStrong hσ m f U) (hv : FourierStrong hσ m g V)
    {s t : ℝ≥0} (hst : s < t) :
    ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖ := by
  obtain ⟨_,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E := E) hσ) hm
  simp only [hu.toFourierWeak.identify hm hT,hv.toFourierWeak.identify hm hT]
  exact T.later hst.le f g

#print axioms weak_unique
#print axioms unique_weak_above
#print axioms unique_strong_below
#print axioms positive_part

end Spectral

end NonLocalLib.Application.E6Continue

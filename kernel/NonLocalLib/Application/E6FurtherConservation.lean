module

public import NonLocalLib.Application.E6FurtherStepMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Mass conservation, including the critical exponent

Every resolvent iterate conserves signed mass. First pass to the
bounded-data evolution, then use L¹ convergence of the truncations.
No pointwise derivative or boundedness on positive strips is assumed.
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

theorem flow_mass (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hm' : max ((finrank ℝ E : ℝ)-σ) 0 / (finrank ℝ E : ℝ) ≤ m)
    (hT : BoundedFlow (bond E σ) m J T) (f : State E) {t : ℝ≥0} (ht : 0 < t) :
    L1.integral (T.evolve t f) = L1.integral f := by
  have hi (v : bounded (volume : Measure E)) {h : ℝ} (hh : 0 < h) (n : ℕ) :
      L1.integral ((J h)^[n] v).val = L1.integral v.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',← ih,L1.integral_eq_integral,L1.integral_eq_integral]
      exact mass_step hσ hm hm' hT.equation hh _
  have hv (v : bounded (volume : Measure E)) :
      L1.integral (T.run t v).val = L1.integral v.val := by
    have he := L1.continuous_integral.continuousAt.tendsto.comp (hT.limit v t ht)
    apply tendsto_nhds_unique he
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (hi v (E6EulerGrid.width_pos ht n) (n+1)).symm)
  obtain ⟨v,hv',_⟩ := truncate f
  have h₁ := L1.continuous_integral.continuousAt.tendsto.comp ((T.uniform hv').tendsto_at t)
  have h₂ := L1.continuous_integral.continuousAt.tendsto.comp hv'
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => (hv (v n)).symm))

-- claim: E6-t9-3@1
/-- Theorem 9.3, arXiv:1104.0306v1 p. 31. Every whole-space weak
solution conserves signed mass at and above m*, including the
critical case. The proof also gives the result for all mild
trajectories supplied by the same L¹ flow. -/
theorem mass_conservation (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hm' : max ((finrank ℝ E : ℝ)-σ) 0 / (finrank ℝ E : ℝ) ≤ m)
    (hu : FourierWeak hσ m f U) {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, U t x) = ∫ x, f x := by
  obtain ⟨_,_,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E := E) hσ) hm
  rw [hu.identify hm hT,← L1.integral_eq_integral,← L1.integral_eq_integral f]
  exact flow_mass hσ hm hm' hT f ht

#print axioms flow_mass
#print axioms mass_conservation

end Spectral

end NonLocalLib.Application.E6Continue

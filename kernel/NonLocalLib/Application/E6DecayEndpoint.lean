module

public import NonLocalLib.Application.E6DecayExtinction
public import NonLocalLib.Application.E6EulerFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A nonvacuous endpoint solution and its extinction

Section 9 of the paper fixes the solution from Theorem 8.3. Below
the critical power the strict p condition there is stronger than the
single endpoint moment in Theorem 9.4. Here we construct the mild
solution at the endpoint itself and also cover the original strong
solution whenever it is given.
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

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

-- claim: E6-t9-4@1
/-- Theorem 9.4, arXiv:1104.0306v1 pp. 28 and 33. For signed
L¹ data in L^((1−m)N/σ), construct the unique mild trajectory and a
finite positive extinction time. Any Fourier weak trajectory with
those data is the same trajectory, so in particular the Section 9
strong solution vanishes. No stricter p assumption is made here. -/
theorem endpoint_extinction (hσ : σ ∈ Ioo (0:ℝ) 2) (hN : σ < (finrank ℝ E:ℝ))
    (hm : m ∈ Ioo (0:ℝ) (((finrank ℝ E:ℝ)-σ)/(finrank ℝ E:ℝ)))
    (f : State E)
    (hf : MemLp (⇑f) (ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ)) volume) :
    ∃ (J : Resolver (volume : Measure E)) (U : ℝ≥0 → State E),
      Stationary volume (bond E σ) m J ∧ Mild J f U ∧
      VeryWeak volume σ (coefficient E σ) m U ∧
      (∀ K : Resolver (volume : Measure E), Stationary volume (bond E σ) m K →
        ∀ V, Mild K f V → V = U) ∧
      (∀ V, FourierWeak hσ m f V → V = U) ∧
      ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, ⇑(U t) =ᵐ[volume] 0 := by
  have hn := hσ.1.trans hN
  have hcrit : m ≤ max ((finrank ℝ E:ℝ) - σ) 0 / (finrank ℝ E:ℝ) :=
    hm.2.le.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  obtain ⟨J,T,hT,h⟩ := E6EulerFull.general_data (μ := (volume : Measure E)) hσ hc hm.1 hcrit
  obtain ⟨U,hU,hV,hall⟩ := h f
  have he : (fun t => T.evolve t f) = U := hall J hT.equation _ (hT.mild hm.1 f)
  refine ⟨J,U,hT.equation,hU,hV,hall,?_,?_⟩
  · exact fun V hv => (funext fun t => hv.identify hm.1 hT t).trans he
  let p := (1-m)*(finrank ℝ E:ℝ)/σ
  have hp : 1 < p := by
    unfold p
    rw [lt_div_iff₀ hσ.1]
    linarith only [(lt_div_iff₀ hn).mp hm.2]
  have hp' := zero_lt_one.trans hp
  change MemLp (⇑f) (ENNReal.ofReal p) volume at hf
  have hi : Integrable (fun x => |f x|^p) := by
    have hi' := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp'.le] using hi'
  rw [← he]
  exact flow_extinction hσ hm.1 hN hp rfl hT hi

#print axioms endpoint_extinction

end Spectral

end NonLocalLib.Application.E6Continue

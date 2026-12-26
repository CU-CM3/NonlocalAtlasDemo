module

public import NonLocalLib.Application.E5CompanionTrajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The L¹-to-L∞ estimate for arbitrary signed integrable data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E6StepRows E6StepIteration E5SmoothingEuler

theorem smoothing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (p : powers E) :
    ∃ C > (0:ℝ), ∀ f : State E, ∀ U, Trajectory p.val f U → ∀ t > (0:ℝ≥0),
      eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
        (C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))) := by
  have hc : 0 < coefficient E 1 := coefficient_pos oneOrder
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder hc (positive p)
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hβ : 0 < decay E p.val 1 1 := by
    apply E6SmoothingEuler.exponent_pos E zero_lt_one
    rw [div_one]
    have h : ((finrank ℝ E:ℝ)-1)/(finrank ℝ E:ℝ) < p.val := p.property
    linarith only [(div_lt_iff₀ hd).mp h]
  have hγ : gamma E p.val = (decay E p.val 1 1)⁻¹ := by rw [gamma,decay,ratio,one_mul]
  have hδ : gamma E p.val/(finrank ℝ E:ℝ) = 1 * ratio E 1 * (decay E p.val 1 1)⁻¹ := by
    rw [hγ,ratio]
    ring
  refine ⟨_,scale_pos (volume : Measure E) (positive p) hc hβ,?_⟩
  intro f U hU t ht
  have he : ‖f‖ = normP volume 1 f := by
    simp only [normP,E6StepMoment.mass,inv_one,rpow_one,L1.norm_eq_integral_norm,
      Real.norm_eq_abs]
  have hi : Integrable (fun x => |f x|^(1:ℝ)) volume := by
    simpa only [rpow_one] using (L1.integrable_coeFn f).abs
  have hb := regularize oneOrder (positive p) hc hT (f := f) le_rfl hβ hi ht
  rw [he,hδ,hγ,hU.weak.boundary.identify (positive p) hT t,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs,Cap] using hb

#print axioms smoothing

end Companion

end NonLocalLib.Application.E6Continue

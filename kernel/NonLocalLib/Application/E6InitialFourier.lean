module

public import NonLocalLib.Application.E6InitialWhole
public import NonLocalLib.Application.E6FurtherUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Time-integrated Fourier norm, including the initial endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Initial
open Spectral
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

variable {J : Resolver (volume : Measure E)}
    {T : Flow (bounded (volume : Measure E))}

theorem fourier (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hf : MemLp (⇑f) ⊤ volume) (hu : FourierWeak hσ m f U)
    (hT : BoundedFlow (bond E σ) m J T) :
    ∃ W : ℝ → Sobolev E hσ, MemLp W 2 (volume.restrict (Ioi 0)) ∧
      (∫ t in Ioi (0:ℝ), ‖W t‖^2) ≤ storage volume m f ∧
      (∀ᵐ t : ℝ, 0 < t → Represents (pressure m ∘ ⇑(U t.toNNReal)) (W t)) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → Equation hσ a b U W := by
  obtain ⟨W,hW,hj⟩ := hu.energy
  let v : bounded (volume : Measure E) := ⟨f,hf⟩
  have hv : InitialData m σ f := fun _ => ⟨⊤,ENNReal.ofReal_lt_top,hf⟩
  have h := weak_solution hσ (coefficient_pos (E := E) hσ) hm hT (data_admissible hv)
  obtain ⟨G,hG,hi⟩ := h.pressure_energy
  have hκ : bond E σ ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
  obtain ⟨hg,hd⟩ := whole hκ hm hT v hG (fun a b ha hb => (hi a b ha hb).1)
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), inverse E hσ (W t) = G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hW] with t ht hw
    have hp := (hw ht).lift
    rw [hu.identify hm hT] at hp
    exact unique_jump hp (hG t ht)
  have hm' : AEStronglyMeasurable W (volume.restrict (Ioi 0)) := by
    have hw : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), direct E hσ (G t) = W t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,he] with t ht hz
      have hp := pressure_mem hσ hm (hG t ht)
      have hi' : Function.Injective (inverse E hσ) := fun A B h' =>
        (bridge E hσ).symm.injective (Subtype.ext h')
      apply hi'
      rw [inverse_direct hσ hp,hz]
    exact (hg.continuousLinearMap_comp (direct E hσ)).aestronglyMeasurable.congr hw
  have hz : (fun t => ‖W t‖^2) =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => ‖G t‖^2 := by
    filter_upwards [he] with t ht
    rw [← ht,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_inverse]
  refine ⟨W,(memLp_two_iff_integrable_sq_norm hm').mpr
    (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr hz.symm),
    (integral_congr_ae hz).trans_le hd,hW,fun a b ha hb => (hj a b ha hb).2⟩

#print axioms fourier

end Initial

end NonLocalLib.Application.E6Continue

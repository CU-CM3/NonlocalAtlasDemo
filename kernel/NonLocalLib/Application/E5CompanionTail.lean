module

public import NonLocalLib.Application.E5CompanionEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The half-line energy bound for arbitrary integrable data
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

theorem tail (p : powers E) (hu : FourierWeak oneOrder p.val f U)
    (hg : ∀ᵐ t : ℝ, 0 < t → Represents (pressure p.val ∘ ⇑(U t.toNNReal)) (G t))
    (hτ : 0 < τ) : MemLp G 2 (volume.restrict (Ici τ)) := by
  have hc : 0 < coefficient E 1 := coefficient_pos oneOrder
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder hc (positive p)
  have hf : InitialData p.val 1 f := fun h => (not_le.mpr (above p) h).elim
  obtain ⟨v,hv,_⟩ := restart oneOrder (positive p) hc hT (data_admissible hf)
    (Real.toNNReal_pos.mpr hτ)
  obtain ⟨V,⟨hV,_,Q,hq,_,hr,_⟩,_⟩ := Initial.construction oneOrder (positive p) v.val v.property
  have hs : MeasurePreserving (fun t : ℝ => t-τ) (volume.restrict (Ioi τ))
      (volume.restrict (Ioi (0:ℝ))) := by
    have hx : (fun t : ℝ => t-τ) ⁻¹' Ioi 0 = Ioi τ := Set.ext fun _ => sub_pos
    rw [← hx]
    exact (measurePreserving_sub_right volume τ).restrict_preimage measurableSet_Ioi
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine MemLp.ae_eq ?_ (hq.comp_measurePreserving hs)
  have hr' := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae hr
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hr',ae_restrict_of_ae hg]
    with t ht hw hG
  have he : V (t-τ).toNNReal = U t.toNNReal := by
    rw [hV.identify (positive p) hT,hu.identify (positive p) hT,hv,← T.add]
    congr 1
    rw [← Real.toNNReal_add (sub_nonneg.mpr (le_of_lt ht)) hτ.le,sub_add_cancel]
  have hp := hw (sub_pos.mpr ht)
  rw [he] at hp
  exact Clock.same_trace hp (hG (hτ.trans ht))

#print axioms tail

end Companion

end NonLocalLib.Application.E6Continue

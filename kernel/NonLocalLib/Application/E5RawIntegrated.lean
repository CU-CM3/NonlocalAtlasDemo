module

public import NonLocalLib.Application.E5RawInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Integrated identity for an energy solution with initial L¹ trace

The physical gradient is transformed without an assumption on
continuity in the open time half-line. Finiteness of the energy
from time zero allows testing on the full initial slab.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

theorem EnergyTrace.integrated (h : EnergyTrace m f U) :
    ∃ P, Integrated m f U P := by
  obtain ⟨W,hw,hi⟩ := h.extension
  let G := E5Physical.trace E ∘ W
  let H := E5Physical.residual E ∘ W
  let P := inverse E oneOrder ∘ G
  have hp (b : ℝ) (hb : 0 < b) : IntegrableOn P (Ioc 0 b) := by
    have hg : MemLp G 2 (volume.restrict (Ioc 0 b)) :=
      (hi b hb).1.continuousLinearMap_comp _
    exact (hg.continuousLinearMap_comp (inverse E oneOrder)).integrable (by norm_num)
  refine ⟨P,hp,hw.mono (fun _ ht ht' => (ht ht').represents.lift),?_⟩
  intro b hb
  obtain ⟨hm,he⟩ := hi b hb
  have hg : MemLp G 2 (volume.restrict (Ioc 0 b)) := hm.continuousLinearMap_comp _
  have hh : MemLp H 2 (volume.restrict (Ioc 0 b)) := hm.continuousLinearMap_comp _
  have ht : TestIdentity U G H 0 b := by
    intro η hη p u
    simp only [he η hη p u,field_pair,Function.comp_apply,G,H]
  apply integrated_ae h hb (hp b hb)
  intro η hη u
  change (∫ t in Ioc 0 b, lin volume u.val (U t.toNNReal) * deriv η t) = _
  rw [ht.boundary hg hh hη u]
  simp only [P,Function.comp_apply,inner_inverse]

#print axioms EnergyTrace.integrated

end NonLocalLib.Application.E5Raw

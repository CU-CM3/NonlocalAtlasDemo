module

public import NonLocalLib.Application.E5FifthExtension
public import NonLocalLib.Application.E5PhysicalResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Existence and comparison with homogeneous bulk energy

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
The statements below deliberately retain the missing bulk L² issue in
Definition 2.2. They give existence, time continuity, an exact uniform
boundary bound, uniqueness of both components in their natural classes,
and (3.12). They do not identify homogeneous and inhomogeneous H¹.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder}

def EnergyPath (m : ℝ) (f : State E) (U : ℝ≥0 → State E) :=
  EnergyTrace m f U ∧ Continuous U

omit [Nontrivial E] in
theorem EnergyPath.weak (h : EnergyPath m f U) : E5Physical.Weak m f U := by
  obtain ⟨W,hw⟩ := h.1.extension
  exact ⟨h.1.initial,h.2,W,transfer (show Agrees U U from Eventually.of_forall fun _ _ => rfl) hw⟩

theorem EnergyPath.unique (hm : 0 < m) (h : EnergyPath m f U)
    (k : EnergyPath m f V) : U = V := by
  obtain ⟨_,_,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder
    (coefficient_pos (E:=E) oneOrder) hm
  exact funext fun t =>
    (h.weak.boundary.identify hm hT t).trans (k.weak.boundary.identify hm hT t).symm

-- claim: E5-t2-1@1
/-- Theorem 2.1, p. 6. Homogeneous energy result only. The uniqueness
clause also compares with traces initially given only almost everywhere
in time. No global L² bound on the value of the extension is asserted. -/
theorem homogeneous_pair (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume) :
    ∃ (U : ℝ≥0 → State E) (W : ℝ → Dir E),
      EnergyPath m f U ∧ RawEquations m U W ∧
      (∀ t, eLpNorm (⇑(U t)) ⊤ volume ≤ eLpNorm (⇑f) ⊤ volume) ∧
      (∀ V, EnergyTrace m f V → Agrees V U ∧ (Continuous V → V = U)) ∧
      (∀ Z, RawEquations m U Z → ∀ᵐ t : ℝ, 0 < t → W t = Z t) := by
  obtain ⟨U,hu,_⟩ := E6Continue.Initial.construction oneOrder hm f hf
  have hp : EnergyPath m f U := ⟨half_space hu,hu.1.time⟩
  obtain ⟨W,hw⟩ := hp.1.extension
  refine ⟨U,W,hp,hw,?_,?_,fun _ hz => extension_unique hw hz⟩
  · intro t
    have h := E6Fifth.nonincreasing hm hu.1 ⊤ le_top (show (0:ℝ≥0) ≤ t from bot_le)
    rwa [hu.1.initial] at h
  intro V hv
  obtain ⟨P,hP⟩ := hp.1.integrated
  obtain ⟨Q,hQ⟩ := hv.integrated
  exact ⟨hQ.unique hP hm,fun h => EnergyPath.unique hm ⟨hv,h⟩ hp⟩

-- claim: E5-t3-2@1
/-- Theorem 3.2 on p. 12. Constructed boundary solution and (3.12)
for all bounded integrable signed data, in the Dirichlet-energy class.
The missing inhomogeneous half-space L² claim is not used. -/
theorem homogeneous_construction (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume) :
    ∃ U, EnergyPath m f U ∧
      (∀ t, MemLp (⇑(U t)) ⊤ volume) ∧
      ∀ g V, EnergyPath m g V → ∀ t, ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (f - g)‖ := by
  obtain ⟨U,hu,_⟩ := E6Continue.Initial.construction oneOrder hm f hf
  have hp : EnergyPath m f U := ⟨half_space hu,hu.1.time⟩
  refine ⟨U,hp,hu.2.1,?_⟩
  intro g V hv t
  rcases (show (0:ℝ≥0) ≤ t from bot_le).eq_or_lt with h|ht
  · rw [← h,hp.1.initial,hv.1.initial]
  have h := E5Physical.physical_comparison hm hp.weak hv.weak ht
  rwa [hp.1.initial,hv.1.initial] at h

#print axioms homogeneous_pair
#print axioms homogeneous_construction

end NonLocalLib.Application.E5Fifth

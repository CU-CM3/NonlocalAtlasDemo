module

public import NonLocalLib.Application.E6ContinueTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Weak solutions in the homogeneous Fourier space

The only test identity in the hypotheses is the zero-boundary
compact C¹ identity (3.2). We quantify over all positive slabs,
so the support can lie anywhere in the open half-space.
Both scalar time integrals are required to exist.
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

abbrev State (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  Lp ℝ 1 (volume : Measure E)

/-- The weak test identity written out in the Fourier completion.
The time derivative of a smooth test is the first coordinate derivative. -/
def Equation (hσ : σ ∈ Ioo (0:ℝ) 2) (a b : ℝ)
    (U : ℝ≥0 → State E) (G : ℝ → Sobolev E hσ) :=
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∀ t, t ∉ Ioo a b → ∀ x, φ (t,x) = 0) →
    ∃ W : ℝ → Sobolev E hσ, (∀ t, Represents (slice φ t) (W t)) ∧
      IntegrableOn (fun t => lin volume (dt φ t) (U t.toNNReal)) (Ioc a b) volume ∧
      IntegrableOn (fun t => ⟪G t,W t⟫) (Ioc a b) volume ∧
      (∫ t in Ioc a b, lin volume (dt φ t) (U t.toNNReal)) =
      (∫ t in Ioc a b, ⟪G t,W t⟫)

/-- Definition 3.1 of arXiv:1104.0306v1, p. 8. The power is signed. -/
structure FourierWeak (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ)
    (f : State E) (U : ℝ≥0 → State E) : Prop where
  initial : U 0 = f
  time : Continuous U
  energy : ∃ G : ℝ → Sobolev E hσ,
    (∀ᵐ t : ℝ, 0 < t → Represents (pressure m ∘ ⇑(U t.toNNReal)) (G t)) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b)) ∧
      Equation hσ a b U G

/-- Definition 6.1 on p. 17. The L¹ derivative is essentially
bounded on each entire positive-time ray and recovers the trajectory
by Bochner integration, excluding singular distributional terms. -/
structure FourierStrong (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ)
    (f : State E) (U : ℝ≥0 → State E) : Prop extends FourierWeak hσ m f U where
  velocity : ∀ τ > (0:ℝ), HasVelocity volume τ (fun t => U t.toNNReal)

theorem FourierWeak.form (h : FourierWeak hσ m f U) :
    Distribution.Form volume (bond E σ) m f U := by
  obtain ⟨G,hG,hi⟩ := h.energy
  refine ⟨h.initial,h.time,fun t => inverse E hσ (G t),?_,?_⟩
  · exact hG.mono fun _ ht ht' => (ht ht').lift
  intro a b ha hb
  obtain ⟨hg,ht⟩ := hi a b ha hb
  refine ⟨hg.continuousLinearMap_comp _,?_⟩
  intro φ hd hk hz
  obtain ⟨W,hW,_,_,he⟩ := ht φ hd hk hz
  refine ⟨fun t => inverse E hσ (W t),fun t => (hW t).lift,?_⟩
  simpa only [inner_inverse] using he

#print axioms FourierWeak.form

end Spectral

end NonLocalLib.Application.E6Continue

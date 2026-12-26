module

public import NonLocalLib.Application.E6InitialFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · E6 Theorem 7.3, the whole-space Fourier construction

This is the boundary part of arXiv:1104.0306v1, Theorem 7.3.
The norm bound is global in time, including arbitrarily close to zero.
The weighted half-space lifting is a separate statement.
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

def BoundedEnergy (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ) (f : State E)
    (U : ℝ≥0 → State E) : Prop :=
  FourierWeak hσ m f U ∧ (∀ t, MemLp (⇑(U t)) ⊤ volume) ∧
    ∃ W : ℝ → Sobolev E hσ, MemLp W 2 (volume.restrict (Ioi 0)) ∧
      (∫ t in Ioi (0:ℝ), ‖W t‖^2) ≤ storage volume m f ∧
      (∀ᵐ t : ℝ, 0 < t → Represents (pressure m ∘ ⇑(U t.toNNReal)) (W t)) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → Equation hσ a b U W

-- claim: E6-t7-3@1
/-- Boundary construction and inequality (7.7), in the Fourier energy.
No boundedness or energy is assumed of the solution being built. -/
theorem construction (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (f : State E)
    (hf : MemLp (⇑f) ⊤ volume) :
    ∃ U, BoundedEnergy hσ m f U ∧ ∀ g V, BoundedEnergy hσ m g V →
      ∀ t : ℝ≥0, ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (f - g)‖ := by
  obtain ⟨_,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E := E) hσ) hm
  obtain ⟨U,hU⟩ := exists_strong hσ hm f (fun _ => ⟨⊤,ENNReal.ofReal_lt_top,hf⟩)
  have hu := hU.toFourierWeak
  refine ⟨U,⟨hu,?_,fourier hσ hm hf hu hT⟩,?_⟩
  · intro t
    let v : bounded (volume : Measure E) := ⟨f,hf⟩
    rw [hu.identify hm hT]
    change MemLp (⇑(T.evolve t v.val)) ⊤ volume
    rw [T.agree]
    exact (T.run t v).property
  intro g V hv t
  rw [hu.identify hm hT,hv.1.identify hm hT]
  have h := T.later (show (0:ℝ≥0) ≤ t from bot_le) f g
  rw [T.zero,T.zero] at h
  exact h

#print axioms construction

end Initial

end NonLocalLib.Application.E6Continue

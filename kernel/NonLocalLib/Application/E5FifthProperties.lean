module

public import NonLocalLib.Application.E5FifthConstruction
public import NonLocalLib.Application.E5ParabolicResult
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Positive-time consequences on the original trace class

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
The initial trace need only be continuous at time zero. The resulting
continuous representative agrees with the unadjusted trace almost everywhere.
The literal zero-data exception and the role of positive-time strips are explicit.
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

open E6Continue.Companion

theorem energy_rep (p : powers E) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace p.val f U) :
    Realizes p.val f U (fun t => evolve p t f) := by
  obtain ⟨V,hV,_⟩ := realizes (E5Harmonic.positive p) hf h
  have he : V = fun t => evolve p t f := hV.1.boundary.path
  rwa [← he]

-- claim: E5-t2-2@1
/-- Theorem 2.2 on p. 6. Order, contraction and conservation hold for
the continuous representative. Strict positivity is equivalent to
nonzero data. The original statement omits this exception. -/
theorem trace_properties (p : powers E) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E, MemLp (⇑f) ⊤ volume → 0 ≤ f →
    ∀ U, EnergyTrace p.val f U →
      ∃ V, Realizes p.val f U V ∧
      (∀ t, (∫ x, V t x) = ∫ x, f x) ∧
      (∀ g Z Y, Realizes p.val g Z Y → ∀ t,
        (f ≤ g → V t ≤ Y t) ∧ ‖V t - Y t‖ ≤ ‖f - g‖) ∧
      ∃ u : ℝ≥0 → E → ℝ, E5Parabolic.OnStrips α u ∧
        ∀ t > (0:ℝ≥0), u t =ᵐ[volume] V t ∧
        ∀ x, 0 ≤ u t x ∧ (0 < u t x ↔ f ≠ 0) := by
  obtain ⟨h₀,_,ho,hl,C,_,α,hα,hr⟩ := E5Parabolic.theorem26 p
  refine ⟨α,hα,?_⟩
  intro f hf hpos U h
  have hv := energy_rep p hf h
  obtain ⟨_,_,_,_,hs,u,hu,hreg⟩ := hr f
  refine ⟨_,hv,?_,?_,?_⟩
  · intro t
    rcases (show (0:ℝ≥0) ≤ t from bot_le).eq_or_lt with ht|ht
    · rw [← ht,h₀]
    exact (hs t ht).1
  · intro g Z Y hY t
    have he : Y = fun t => evolve p t g := hY.1.boundary.path
    rw [he]
    exact ⟨fun hfg => ho t hfg,by
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (hl t).dist_le_mul f g⟩
  by_cases hz : f = 0
  · refine ⟨fun _ _ => 0,?_,?_⟩
    · intro a ha
      exact ⟨1,one_pos,fun s t _ _ x y => by rw [dist_self]; positivity⟩
    intro t ht
    have hv' := hv.1.boundary.fourier.toFourierWeak
    have he := E6Fifth.no_restart (E5Harmonic.positive p) hv'
      (show (0:ℝ≥0) ≤ t from bot_le) (hv'.initial.trans hz)
    refine ⟨?_,fun _ => ⟨le_rfl,by simp [hz]⟩⟩
    rw [he]
    exact (Lp.coeFn_zero _ _ _).symm
  refine ⟨u,(hreg hpos).1,fun t ht => ⟨(hu t ht).1,?_⟩⟩
  intro x
  obtain ⟨ha,hb⟩ := (hreg hpos).2 t ht x
  exact ⟨ha,fun _ => hz,hb⟩

#print axioms trace_properties

end NonLocalLib.Application.E5Fifth

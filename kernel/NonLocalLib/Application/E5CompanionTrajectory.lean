module

public import NonLocalLib.Application.E5CompanionTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · L¹ boundary trajectories with finite energy on every positive half-line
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

open Distribution

structure Trajectory (m : ℝ) (f : State E) (U : ℝ≥0 → State E) : Prop where
  initial : U 0 = f
  time : Continuous U
  extension : ∃ H : ℝ → Dir E, Equations m U H ∧ Identity U H ∧
    ∀ τ : ℝ, 0 < τ → MemLp H 2 (volume.restrict (Ici τ))

omit [Nontrivial E] in
theorem Trajectory.weak (h : Trajectory m f U) : E5Physical.Weak m f U := by
  obtain ⟨H,he,_⟩ := h.extension
  exact ⟨h.initial,h.time,H,he⟩

theorem trajectory_of_fourier (p : powers E) (hu : FourierWeak oneOrder p.val f U) :
    Trajectory p.val f U := by
  obtain ⟨G,hG,hi⟩ := hu.energy
  refine ⟨hu.initial,hu.time,lift E ∘ G,⟨?_,?_⟩,identity (fun a b ha hb => (hi a b ha hb).2),
    fun _ hτ => (tail p hu hG hτ).continuousLinearMap_comp _⟩
  · filter_upwards [hG] with t ht ht'
    rw [hasTrace_iff,Function.comp_apply,(lift_values _).1]
    exact ht ht'
  intro a b ha hb
  obtain ⟨hg,he⟩ := hi a b ha hb
  have ht : CompactIdentity volume (bond E 1) a b U (fun t => inverse E oneOrder (G t)) := by
    intro φ hd hk hz
    obtain ⟨W,hW,_,_,h⟩ := he φ hd hk hz
    refine ⟨fun t => inverse E oneOrder (W t),fun t => (hW t).lift,?_⟩
    simpa only [inner_inverse] using h
  refine ⟨hg.continuousLinearMap_comp _,?_⟩
  intro η hη q u
  have h₁ := separated ht u.property.1 u.property.2 (face_lift u) hη
  rw [h₁,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [inner_inverse,Function.comp_apply,field_pair,(lift_values _).1,(lift_values _).2,
    inner_zero_right,add_zero]
  rw [show ⟪q.val 0 • face u,G t⟫ = q.val 0 * ⟪face u,G t⟫ from
    real_inner_smul_left (face u) (G t) (q.val 0),mul_assoc]

theorem trajectory_iff (p : powers E) :
    Trajectory p.val f U ↔ E5Physical.Weak p.val f U :=
  ⟨Trajectory.weak,fun h => trajectory_of_fourier p h.boundary.fourier.toFourierWeak⟩

#print axioms trajectory_of_fourier
#print axioms trajectory_iff

end Companion

end NonLocalLib.Application.E6Continue

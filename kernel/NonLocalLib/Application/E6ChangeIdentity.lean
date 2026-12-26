module

public import NonLocalLib.Application.E6ChangeConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · All weighted energy tests with compact C¹ boundary values
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

open Layer

def HasTrace (Z : Dir E hσ) (w : E → ℝ) := ∃ V : Sobolev E hσ, Boundary Z V ∧ Represents w V

def WeakIdentity (hσ : σ ∈ Ioo (0:ℝ) 2) (a b : ℝ)
    (U : ℝ≥0 → State E) (H : ℝ → Dir E hσ) :=
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∀ t, t ∉ Ioo a b → ∀ x, φ (t,x) = 0) →
    (∃ Z : ℝ → Dir E hσ, ∀ t, HasTrace (Z t) (slice φ t)) ∧
      ∀ Z : ℝ → Dir E hσ, (∀ t, HasTrace (Z t) (slice φ t)) →
      IntegrableOn (fun t => lin volume (dt φ t) (U t.toNNReal)) (Ioc a b) volume ∧
      IntegrableOn (fun t => ⟪H t,Z t⟫) (Ioc a b) volume ∧
      (∫ t in Ioc a b, lin volume (dt φ t) (U t.toNNReal)) =
      mu σ * (∫ t in Ioc a b, ⟪H t,Z t⟫)

theorem identity_of_boundary {G : ℝ → Sobolev E hσ}
    (h : EquationAt hσ (scale hσ) a b U G) :
    WeakIdentity hσ a b U (fun t => Layer.extension E hσ (G t)) := by
  intro φ hd hk hz
  obtain ⟨W,hW,hl,hr,hx⟩ := h φ hd hk hz
  refine ⟨⟨fun t => Layer.extension E hσ (W t),fun t =>
    ⟨W t,trace_extension _,hW t⟩⟩,?_⟩
  intro Z hZ
  have he : (fun t => ⟪Layer.extension E hσ (G t),Z t⟫) =
      (fun t => Column.cost hσ * ⟪G t,W t⟫) := by
    funext t
    obtain ⟨V,h₁,h₂⟩ := hZ t
    rw [half_space _ h₁,same_trace h₂ (hW t)]
  rw [he,integral_const_mul,← mul_assoc]
  exact ⟨hl,hr.const_mul _,hx⟩

#print axioms identity_of_boundary

end Clock

end NonLocalLib.Application.E6Continue

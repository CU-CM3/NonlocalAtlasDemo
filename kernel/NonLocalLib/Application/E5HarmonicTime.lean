module

public import NonLocalLib.Application.E5HarmonicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The compact separated tests of the extension problem

In (2.2) take the product of a compact space test, a compact vertical
profile and a compact time test. The energy hypotheses are local on
positive finite time intervals. This includes the L¹ energy solution
class in Definition 2.3 without requiring the stronger ray bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E6Continue.Distribution

variable {G : ℝ → Sobolev E oneOrder} {H : ℝ → Modes E} {η : ℝ → ℝ}

def TestIdentity (U : ℝ≥0 → State E) (G : ℝ → Sobolev E oneOrder) (H : ℝ → Modes E)
    (a b : ℝ) : Prop :=
  ∀ η, TimeTest a b η → ∀ p : Height, ∀ ψ : tests E,
    p.val 0 * (∫ t in Ioc a b, lin volume ψ.val (U t.toNNReal) * deriv η t) =
      ∫ t in Ioc a b, (⟪p.val 0 • face ψ,G t⟫ + ⟪mode p ψ,H t⟫) * η t

/-- The continuous L¹ boundary representative with an upper-half-space
energy extension. This formulation uses just the separated tests of
(2.2), so conclusions proved for this class apply also when all compact
C¹ tests are required. -/
structure Boundary (m : ℝ) (f : State E) (U : ℝ≥0 → State E) : Prop where
  initial : U 0 = f
  time : Continuous U
  energy : ∃ (G : ℝ → Sobolev E oneOrder) (H : ℝ → Modes E),
    (∀ᵐ t : ℝ, 0 < t → (G t,H t) ∈ upper E ∧
      Represents (pressure m ∘ ⇑(U t.toNNReal)) (G t)) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b)) ∧
      MemLp H 2 (volume.restrict (Ioc a b)) ∧ TestIdentity U G H a b

theorem weighted_time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℝ → X} (hη : TimeTest a b η) (hp : MemLp P 2 (volume.restrict (Ioc a b))) :
    IntegrableOn (fun t => η t • P t) (Ioc a b) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hη.1.continuous.continuousOn
  have hi := hp.integrable (by norm_num)
  apply (hi.norm.const_mul M).mono' (hη.1.continuous.aestronglyMeasurable.smul
    hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change ‖η t • P t‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _ ⟨ht.1.le,ht.2⟩) (norm_nonneg _)

theorem TestIdentity.fixed (h : TestIdentity U G H a b) (hg : MemLp G 2 (volume.restrict (Ioc a b)))
    (hh : MemLp H 2 (volume.restrict (Ioc a b))) (hη : TimeTest a b η) (p : Height)
    (hp : p.val 0 = 1) (ψ : tests E) :
    (∫ t in Ioc a b, lin volume ψ.val (U t.toNNReal) * deriv η t) =
      (∫ t in Ioc a b, ⟪face ψ,G t⟫ * η t) +
      ⟪∫ t in Ioc a b, η t • H t,mode p ψ⟫ := by
  have h₁ : IntegrableOn (fun t => ⟪face ψ,G t⟫ * η t) (Ioc a b) := by
    apply (Integrable.const_inner (𝕜 := ℝ) (face ψ) (weighted_time hη hg)).congr
    exact Eventually.of_forall fun t => (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  have h₂ : IntegrableOn (fun t => ⟪mode p ψ,H t⟫ * η t) (Ioc a b) := by
    apply (Integrable.const_inner (𝕜 := ℝ) (mode p ψ) (weighted_time hη hh)).congr
    exact Eventually.of_forall fun t => (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  have he := h η hη p ψ
  simp only [hp,one_mul,one_smul,add_mul] at he
  rw [he,integral_add h₁ h₂,real_inner_comm (mode p ψ),
    ← integral_inner (weighted_time hη hh)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => ((real_inner_smul_right _ _ _).trans (mul_comm _ _)).symm

theorem TestIdentity.boundary (h : TestIdentity U G H a b) (hg : MemLp G 2 (volume.restrict (Ioc a b)))
    (hh : MemLp H 2 (volume.restrict (Ioc a b))) (hη : TimeTest a b η) (ψ : tests E) :
    (∫ t in Ioc a b, lin volume ψ.val (U t.toNNReal) * deriv η t) =
      ∫ t in Ioc a b, ⟪face ψ,G t⟫ * η t := by
  let p := Height.sample 1 0
  have hp : p.val 0 = 1 := Height.sample_zero _ _
  let Y := ∫ t in Ioc a b, η t • H t
  have he (q : Height) (hq : q.val 0 = 1) (f : tests E) : ⟪Y,mode p f⟫ = ⟪Y,mode q f⟫ :=
    add_left_cancel ((h.fixed hg hh hη p hp f).symm.trans (h.fixed hg hh hη q hq f))
  rw [h.fixed hg hh hη p hp ψ,annihilate Y p he ψ,add_zero]

end NonLocalLib.Application.E5Harmonic

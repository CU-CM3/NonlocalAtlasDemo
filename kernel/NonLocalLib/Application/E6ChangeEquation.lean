module

public import NonLocalLib.Application.E6ChangeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The transport of the complete test identity under time dilation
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

def speed (c : ℝ) (U : ℝ≥0 → State E) (t : ℝ≥0) := U (c.toNNReal*t)

omit [Nontrivial E] in
theorem speed_eq (hc : 0 < c) (U : ℝ≥0 → State E) (t : ℝ) :
    speed c U t.toNNReal = U (c*t).toNNReal := by
  rw [speed,Real.toNNReal_mul hc.le]

def EquationAt (hσ : σ ∈ Ioo (0:ℝ) 2) (c a b : ℝ)
    (U : ℝ≥0 → State E) (G : ℝ → Sobolev E hσ) :=
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∀ t, t ∉ Ioo a b → ∀ x, φ (t,x) = 0) →
    ∃ W : ℝ → Sobolev E hσ, (∀ t, Represents (slice φ t) (W t)) ∧
      IntegrableOn (fun t => lin volume (dt φ t) (U t.toNNReal)) (Ioc a b) volume ∧
      IntegrableOn (fun t => ⟪G t,W t⟫) (Ioc a b) volume ∧
      (∫ t in Ioc a b, lin volume (dt φ t) (U t.toNNReal)) =
      c * (∫ t in Ioc a b, ⟪G t,W t⟫)

theorem equation (hc : 0 < c) {G : ℝ → Sobolev E hσ}
    (h : Equation hσ (c*a) (c*b) U G) :
    EquationAt hσ c a b (speed c U) (fun t => G (c*t)) := by
  intro φ hd hk hz
  obtain ⟨ψ,hd',hk',hz',he,ht⟩ := test_change hc hd hk hz
  obtain ⟨W,hW,hl,hr,hx⟩ := h ψ hd' hk' hz'
  have hp : (fun t : ℝ => lin volume (dt φ t) (speed c U t.toNNReal)) =
      (fun t : ℝ => c * lin volume (dt ψ (c*t)) (U (c*t).toNNReal)) := by
    funext t
    rw [speed_eq hc,lin,lin,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [ht,mul_left_comm]
  refine ⟨fun t => W (c*t),fun t => by rw [← he];exact hW _,?_,dilate_int hc hr,?_⟩
  · rw [hp]
    exact (dilate_int hc hl).const_mul c
  rw [hp,integral_const_mul,integral_change hc (fun t => lin volume (dt ψ t) (U t.toNNReal)),hx,
    integral_change hc (fun t => ⟪G t,W t⟫)]

#print axioms equation

end Clock

end NonLocalLib.Application.E6Continue
